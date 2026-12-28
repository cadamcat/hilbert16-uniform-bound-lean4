import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularJetThresholds
import Hilbert16.CleanRoom.Calculus.AngularReadyJoins
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ContinuedReads
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Angular estimates read at the clear points of a band

The angular law of one scalar evaluates it on every family of its working request, in rooms with
narrower collars. A point of a usable band which lies above the good contour of the previous band stays
in the band under every such narrowing. At these points beyond a common threshold the zero-prefix raw of
the band has a representative at the retained determination with bounded ordinary jets, close to those of
the limiting coefficient, and with jets smaller than every power of the earliest free scale in them. Above
the good contour of the band itself the next raw is read as well, up to an exponentially small error.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,197–205,494–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- A point of a usable band after the cut, on or above the real axis, which lies above the good contour
of the previous band. Source: `02-flags.tex:581–634`; `03-separation.tex:115–130`. -/
structure ClearPoint {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ) :
    Prop where
  past : T.workingAnchor - W.backstep < z.re
  upward : 0 ≤ signedHeight sign z
  usable : z ∈ usablePacketBand T sign j
  above : ∀ h : 0 < j.val, (T.geometry.room sign ⟨j.val - 1, by omega⟩).good z.re < signedHeight sign z

/-- The estimates of one zero-prefix raw at a representative. -/
structure BandRead (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (M weight ε : ℝ) (logs : Fin k → ℝ)
    {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace (n + k)}
    (r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag Y) : Prop where
  ordinary : ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y‖ ≤ M
  close : ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y -
      complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value) Y‖ ≤ ε
  free : ∀ word ∈ R.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l → j ≤ F.freeNode l →
    Real.exp (weight * logs l) *
      ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y‖ ≤ ε

/-- The next zero-prefix raw, or the limiting coefficient after the last band, at the same point. -/
structure BandSeam (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (error : ℝ) (lift : Bool → Fin m → Tag)
    {sign : Bool} {j : Fin m} {Y : ComplexSpace (n + k)}
    (r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y) : Prop where
  next : ∀ h : j.val + 1 < m, ∃ r' : RepresentativeAt (K.raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩)
      (lift sign ⟨j.val + 1, h⟩) Y, ∀ word ∈ R.derivatives,
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y -
      complexIndependentJet word ((K.raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).value r'.representative) Y‖ ≤
        error
  last : j.val + 1 = m → ∀ word ∈ R.derivatives,
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y -
      complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value) Y‖ ≤ error

/-- The estimates of a raw for the words of one request hold for the words of a request with fewer words. -/
theorem BandRead.ofWords {R R' : PacketRequest m n k b} (words : R'.derivatives ⊆ R.derivatives) {M weight ε : ℝ}
    {logs : Fin k → ℝ} {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace (n + k)}
    {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag Y} (read : BandRead K R M weight ε logs r) :
    BandRead K R' M weight ε logs r :=
  ⟨fun word mem => read.ordinary word (words mem), fun word mem => read.close word (words mem),
    fun word mem => read.free word (words mem)⟩

/-- The seam of a raw for the words of one request holds for the words of a request with fewer words. -/
theorem BandSeam.ofWords {R R' : PacketRequest m n k b} (words : R'.derivatives ⊆ R.derivatives) {error : ℝ}
    {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Y : ComplexSpace (n + k)}
    {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y} (seam : BandSeam K R error lift r) :
    BandSeam K R' error lift r :=
  ⟨fun h => let ⟨r', near⟩ := seam.next h; ⟨r', fun word mem => near word (words mem)⟩,
    fun last word mem => seam.last last word (words mem)⟩

/-- A clear point stays in the usable band of every response of the family which keeps its joins and whose rooms have
started, and a point above the own good contour is on the fringe of the response.
Source: `03-separation.tex:91–130`; `04-calculus.tex:93–122`. -/
theorem ClearPoint.narrow {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {seed : ∀ i, PacketFlagEvaluation K (A.test i)} (O : FlagPacketResponse A seed) {i : ι} {sign : Bool}
    {j : Fin m} {z : ℂ} (clear : ClearPoint (A.test i) sign j z)
    (started : ∀ sign j, ((O.family.test i).geometry.room sign j).start < z.re)
    (keeps : O.KeepsJoins) :
    z ∈ usablePacketBand (O.family.test i) sign j ∧
      (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
        z ∈ ((O.family.test i).geometry.room sign j).fringe) := by
  let G := (O.family.test i).geometry
  let H := (A.test i).geometry
  have old (l : Fin m) : (H.room sign l).start < z.re := by
    rw [H.common_start sign l, ← H.common_start sign j]
    exact clear.usable.1.1
  have same (l : Fin m) := O.contours i sign l z.re (started sign l) (old l)
  have below : signedHeight sign z ≤ (G.room sign j).side z.re := by
    rw [(same j).2]
    exact clear.usable.2
  have order := (G.room sign j).ordered z.re (started sign j)
  have width := (G.room sign j).side_positive z.re (started sign j)
  have low : (G.room sign j).lower z.re < signedHeight sign z := by
    by_cases root : j.val = 0
    · have h := (G.root_ray j root sign z.re (started sign j)).2.1
      have zero : signedHeight sign ((z.re : ℝ) : ℂ) = 0 := by cases sign <;> simp [signedHeight]
      rw [zero, Complex.ofReal_re] at h
      exact h.trans_le clear.upward
    · have h0 : 0 < j.val := Nat.pos_of_ne_zero root
      have edge := G.entering_boundary sign j h0 z.re ((G.common_start sign j) ▸ started sign j)
      have collar := (G.room sign ⟨j.val - 1, by omega⟩).collar_positive z.re (started sign _)
      have above := clear.above h0
      rw [← keeps.2 i sign ⟨j.val - 1, by omega⟩ z.re (started sign _) (old _)] at above
      rw [edge]
      linarith
  have inside : z ∈ (G.room sign j).domain := ⟨started sign j, low, by linarith [order.2.2]⟩
  refine ⟨⟨inside, below⟩, fun high => ⟨inside, ?_, below⟩⟩
  have collar := (G.room sign j).collar_positive z.re (started sign j)
  rw [← keeps.2 i sign j z.re (started sign j) (old j)] at high
  linarith

/-- An evaluation of a raw supplies a representative at a given determination and input.
Source: `04-calculus.tex:95–109`. -/
theorem _root_.Hilbert16.Blueprint.LiftedEvaluation.representative_at {d : ℕ} {g : LiftedFunction Tag d} {domain : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g domain input) {z : ℂ} (inside : z ∈ domain) {tag : Tag}
    (lift : E.lift = tag) {Y : ComplexSpace d} (place : input z = Y) :
    ∃ r : RepresentativeAt g tag Y, ∀ word, E.jet word z = complexIndependentJet word (g.value r.representative) Y := by
  subst place lift
  obtain ⟨V, r, _, hit, same, read⟩ := E.locally_represented z inside
  exact ⟨⟨r, (read z ⟨hit, inside⟩).1, same⟩, (read z ⟨hit, inside⟩).2⟩

open Hilbert16.InversePackets.DatumEstimates in
/-- The estimates of the angular answer to one request: a demand, a prepared request and cleanup truncations whose
working request carries the estimates (the body of `TargetAngularPacketEstimatesAt`).
Source: `04-calculus.tex:46–77,110–122,197–205,494–605`. -/
def TargetAngularAnswerBody (C : PacketCore Tag F n b) (datum : PacketData C) (continuation : RoomComplexPathSupply C datum)
    (request demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request) : Prop :=
  let W := (datum.plan prepared).working
  request.Refines demand ∧ continuation.ready demand prepared ∧ WorkingRequest request W ∧
  (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) ∧
  EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) ∧
  CleanupTermsFit cut W ∧
  (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) ∧
  (∀ sign (j : Fin m) (h : j.val + 1 < m),
    ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
      backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ W.domainUses) ∧
  ∀ (ι : Type) (tests : ControlledPacketTests F b W ι)
    (flag : ∀ a, PacketFlagEvaluation C (tests.test a)),
    tests.Covers (datum.plan prepared).comparisons → tests.InAngularRooms →
    Blueprint.FamilyCapControl tests.test →
    continuation.rooms.familyRoom prepared ι tests → OrdinaryTaylorControl tests W.taylorOrder →
    ∃ response : FlagPacketResponse tests flag,
      continuation.evaluations.accepts prepared ι response.family response.evaluation ∧
      continuation.rooms.familyRoom prepared ι response.family ∧
      (∃ side : ℝ, W.minimumSideWeight ≤ side ∧
        ∀ a, (response.family.test a).geometry.sideWeight = side) ∧
      Nonempty (OrdinaryTaylorControl response.family W.taylorOrder) ∧
      (∀ a, (response.family.test a).ordinary = (tests.test a).ordinary) ∧
      (∀ a, (tests.test a).workingAnchor ≤ (response.family.test a).workingAnchor) ∧
      PlannedCuts (datum.plan prepared) response ∧
      ResponseSourceLosses response ∧
      TargetAngularPacketBounds response ∧ TargetCleanedTransitions cut response

open Hilbert16.InversePackets.DatumEstimates in
/-- The answer of the angular estimates to one request: its estimates, and cleanup truncations whose terms are below one
more than the budget of their transition. Source: `03-separation.tex:132–147`; `04-calculus.tex:46–77,110–122,494–605`. -/
def TargetAngularAnswer (C : PacketCore Tag F n b) (datum : PacketData C) (continuation : RoomComplexPathSupply C datum)
    (request demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request) : Prop :=
  TargetAngularAnswerBody C datum continuation request demand prepared cut ∧
    ∀ t ht h0, ∀ a ∈ (cut t ht h0).terms, a < max 0 t.budget + 1

open Hilbert16.InversePackets.DatumEstimates in
/-- One answer of the angular estimates reads the scalar at the clear points of every family of its working request.
Source: `04-calculus.tex:46–77,95–109,197–205,494–605`. -/
theorem bandReads_of_answer {D : PacketData K} {continuation : RoomComplexPathSupply K D} (full : FullForwardData D)
    (R : PacketRequest m n k b) {demand prepared : PacketRequest m n k b} {cut : CleanupTruncations K R}
    (answer : TargetAngularAnswerBody K D continuation R demand prepared cut)
    (keptJoins : ∀ l, l ∈ (D.plan prepared).working.retainedJoins) :
    let W := (D.plan prepared).working
    R.Refines W ∧
      (∀ j ∈ R.retainedJoins, W.maximumJoinEpsilon j = R.maximumJoinEpsilon j) ∧ ∀ {ι : Type} (A : ControlledPacketTests F b W ι)
      (seed : ∀ i, PacketFlagEvaluation K (A.test i)), D.Admits prepared A →
        Nonempty (OrdinaryTaylorControl A W.taylorOrder) →
        ∃ M p : ℝ, 0 < M ∧ 0 < p ∧ ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign (j : Fin m) z, ClearPoint (A.test i) sign j z → ForwardTarget A far i z →
            ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
              BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
              (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
                BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                  (seed i).lift r) := by
  classical
  obtain ⟨refines, ready, working, _, _, _, _, _, serve⟩ := answer
  intro W
  have into : R.Refines W := refines.trans (continuation.refines _ _ ready)
  refine ⟨into, fun j held => working.retained_epsilon j held, fun {ι} A seed admission taylor => ?_⟩
  obtain ⟨control⟩ := taylor
  obtain ⟨O, _, _, _, _, _, _, _, _, bounds, _⟩ := serve ι A seed (full.covers prepared A) admission.1 A.cap_control
    (continuation.rooms.selected_angular prepared ι A admission seed) control
  obtain ⟨M, p, base, positive, rate, commonBase, starts, room, nextRoom, ordinary, converge, decay, seam⟩ := bounds
  have input (i : ι) (z : ℂ) : (O.family.test i).input z = (A.test i).input z := by
    obtain ⟨free, _, _, _, _, value⟩ := O.same_inputs i
    simp only [PacketTest.input, free, value]
  refine ⟨M, p, positive, rate, fun weight ε hε => ?_⟩
  -- one threshold for all the requested words
  have near (word : List (ComplexDerivativeSlot (n + k))) : ∃ H : RateThreshold m, CommonFar A H ∧
      (word ∈ R.derivatives → OrdinaryDerivativeWord word →
        ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (O.family.test i) sign j → ForwardTarget A base i z →
          H.Ready (A.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value)
              ((O.family.test i).input z)‖ ≤ ε) := by
    by_cases known : word ∈ R.derivatives ∧ OrdinaryDerivativeWord word
    · obtain ⟨H, common, close⟩ := converge word (into.2.2.1 known.1) known.2 ε hε
      exact ⟨H, common, fun _ _ => close⟩
    · exact ⟨⟨[]⟩, CommonFar.nil (A := A), fun h₁ h₂ => (known ⟨h₁, h₂⟩).elim⟩
  have tiny (pair : List (ComplexDerivativeSlot (n + k)) × Fin k) : ∃ H : RateThreshold m, CommonFar A H ∧
      (pair.1 ∈ R.derivatives → EarliestFreeDerivative (F := F) pair.1 pair.2 →
        ∀ i sign (j : Fin m), j ≤ F.freeNode pair.2 → ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          ForwardTarget A base i z → H.Ready (A.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode pair.2) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet pair.1 z‖ ≤ ε) := by
    by_cases known : pair.1 ∈ R.derivatives ∧ EarliestFreeDerivative (F := F) pair.1 pair.2
    · obtain ⟨H, common, close⟩ := decay pair.1 (into.2.2.1 known.1) pair.2 known.2 weight ε hε
      exact ⟨H, common, fun _ _ => close⟩
    · exact ⟨⟨[]⟩, CommonFar.nil (A := A), fun h₁ h₂ => (known ⟨h₁, h₂⟩).elim⟩
  choose H₁ common₁ near using near
  choose H₂ common₂ tiny using tiny
  let words := R.derivatives.toList
  let pairs := words.flatMap fun word => (List.finRange k).map fun l => (word, l)
  let far : RateThreshold m := ⟨base.comparisons ++ (words.flatMap (fun word => (H₁ word).comparisons) ++
    pairs.flatMap (fun pair => (H₂ pair).comparisons))⟩
  refine ⟨far, ?_, fun i sign j z clear target => ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact commonBase e h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨word, _, mem⟩ := List.mem_flatMap.mp h
      exact common₁ word e mem
    · obtain ⟨pair, _, mem⟩ := List.mem_flatMap.mp h
      exact common₂ pair e mem
  have targetBase : ForwardTarget A base i z :=
    ⟨target.1, target.2.1, fun e he => target.2.2 e (List.mem_append_left _ he)⟩
  obtain ⟨here, onFringe⟩ := clear.narrow O ((starts i z targetBase).1 clear.past)
    (O.keepsJoins_of_retained keptJoins)
  have tag (l : Fin m) : ((O.evaluation i).raw sign ⟨l.castSucc, 0⟩).lift = (seed i).lift sign l :=
    ((O.evaluation i).raw_lift sign l 0).trans (O.lifts i sign l)
  obtain ⟨r, read⟩ := ((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).representative_at
    (room i sign j z here targetBase) (tag j) (input i z)
  refine ⟨r, ⟨fun word mem ord => ?_, fun word mem ord => ?_, fun word mem l first later => ?_⟩, fun high => ?_⟩
  · rw [← read]
    exact ordinary word (into.2.2.1 mem) ord i sign j z here targetBase
  · have h := near word mem ord i sign j z here targetBase (fun e he => target.2.2 e
      (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨word, Finset.mem_toList.mpr mem, he⟩))))
    rwa [read, input] at h
  · have h := tiny (word, l) mem first i sign j later z here targetBase (fun e he => target.2.2 e
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(word, l),
        List.mem_flatMap.mpr ⟨word, Finset.mem_toList.mpr mem, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩, he⟩))))
    rwa [read, ← (O.same_inputs i).2.1] at h
  · have fringe := onFringe high
    have scale : ((O.family.test i).geometry.determination sign j).scale j z =
        ((A.test i).geometry.determination sign j).scale j z := by
      simp only [BandDetermination.scale, O.family_logarithm i sign j z fringe.1]
    have gap (word) (mem : word ∈ R.derivatives) := seam word (into.2.2.1 mem) i sign j z fringe targetBase
    refine ⟨fun h => ?_, fun final word mem => ?_⟩
    · obtain ⟨r', read'⟩ := ((O.evaluation i).raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).representative_at
        (nextRoom i sign j z fringe targetBase h) (tag ⟨j.val + 1, h⟩) (input i z)
      refine ⟨r', fun word mem => ?_⟩
      have h' := gap word mem
      rwa [nextZeroPrefixJet, dif_pos h, read, read', scale] at h'
    · have h' := gap word mem
      rwa [nextZeroPrefixJet, dif_neg (by omega), read, input, scale] at h'


/-- Band reads at one working request for families with the specified admission.
The bound, decay and lead are fixed with the controls before the family is chosen.
Source: `03-separation.tex:91–101`; `04-calculus.tex:46–77,95–109,197–205,494–605`. -/
def AngularBandReadsAtUsing (K : PacketCore Tag F n b)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (R W : PacketRequest m n k b)
    (admission : ∀ {ι : Type}, ControlledPacketTests F b W ι → Prop) : Prop :=
  ∀ hard : FamilyControls m, ∃ (M p : ℝ) (lead : ℝ → ℝ → ℝ), 0 < M ∧ 0 < p ∧ (∀ weight ε, 0 ≤ lead weight ε) ∧
  ∀ {ι : Type} (A : ControlledPacketTests F b W ι)
    (seed : ∀ i, PacketFlagEvaluation K (A.test i)), A.WithinControls hard →
      Nonempty (OrdinaryTaylorControl A W.taylorOrder) → admission A →
      (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i sign (j : Fin m) z, ClearPoint (A.test i) sign j z →
          (A.test i).workingAnchor - W.backstep + lead weight ε < z.re → ForwardTarget A far i z →
          ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
            BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
            (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
              BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                (seed i).lift r)

/-- The band reads of a scalar at the clear points of every family of one working request within given controls, a
lead beyond the cuts of the members, whose seeds have as lifts the marks of the free logarithms of the members: the bound,
the decay and the lead at each weight and accuracy are fixed with the controls, before the family.
Source: `03-separation.tex:91–101`; `04-calculus.tex:46–77,95–109,197–205,494–605`. -/
def AngularBandReadsAt {Tag' : Type} (K : PacketCore Tag F n b) (D : PacketCore Tag' F n b) (power : ℝ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (R W : PacketRequest m n k b) : Prop :=
  AngularBandReadsAtUsing K mark R W (fun A => ChartCarries D power A)

#print axioms BandRead.ofWords
#print axioms BandSeam.ofWords
#print axioms ClearPoint.narrow
#print axioms bandReads_of_answer

end Hilbert16.CleanRoom
