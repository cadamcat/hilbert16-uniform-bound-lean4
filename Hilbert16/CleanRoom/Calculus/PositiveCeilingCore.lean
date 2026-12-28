import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedThroughTheta
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularAssembly
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeiling
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveZeroPackets
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The analytic core from its two parts, the deleted children by contradiction over the angles

The analytic core splits into the deleted negative children and the estimates inside the contours; each part chooses
its own room, ceiling and angle, and the core takes the intersection and the minima.

The part of the deleted children follows from a statement on sequences. A configuration below a ceiling is a request
which agrees with the words before the ceiling, a ready input whose working request works for it, a family in the
rooms of the continuation and an admitted response, with the hypotheses of the core. If, along every sequence of
configurations whose retained and other angles are below `1 / (q + 1)` and of their points ready at the level `q`, the
deleted children are bounded with one constant eventually, then one ceiling serves all configurations, each with one
constant and one level (`ceiling_of_sequences`). The sequence statement is what the separation argument gives on one
certified family through the points.
Source: `03-separation.tex:91–147,1096–1110,1335–1354`; `04-calculus.tex:103–109,417–425,494–558`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The part of the analytic core on the deleted negative children. Source: `04-calculus.tex:494–537`. -/
def NegativeCore (D : PacketData C) (continuation : RoomComplexPathSupply C D) : Prop :=
  C.tree.array.IsPositive → ZeroPrefixPruned C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ J : ℕ,
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ angle gapBudget : ℝ, 0 < angle ∧ 0 < gapBudget ∧
          ∀ demand Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request'.RefinesExceptAngles demand → continuation.ready demand Q →
            request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
            closure W.ordinary.larger ⊆ room →
            lower ≤ W.minimumSideWeight →
            (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
            (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
            EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
            (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
              A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
                continuation.evaluations.accepts Q ι O.family O.evaluation →
                continuation.rooms.familyRoom Q ι O.family →
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
                (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
                NegativeChildrenSmall (D.plan Q) request'
                    (fun t => t ∈ request'.transitions ∨ t.budget ≤ gapBudget) O

/-- The part of the analytic core inside the contours. Source: `04-calculus.tex:540–605`. -/
def InsideCore (D : PacketData C) (continuation : RoomComplexPathSupply C D) : Prop :=
  CertifiedThroughTheta D → C.tree.array.IsPositive → ZeroPrefixBranches C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (lead : ℝ),
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ angle : ℝ, 0 < angle ∧
          ∀ demand Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request'.RefinesExceptAngles demand → continuation.ready demand Q →
            request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
            closure W.ordinary.larger ⊆ room →
            lower ≤ W.minimumSideWeight →
            (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
            (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
            EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
            (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
              A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
                continuation.evaluations.accepts Q ι O.family O.evaluation →
                continuation.rooms.familyRoom Q ι O.family →
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
                (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
                ZeroPrefixGaps request' O →
                ZeroPrefixJetBoundsInside request' O lead ∧ ZeroPrefixJetLimitsInside request' O ∧
                  ZeroPrefixFreeDecayInside request' O

/-- The analytic core from its two parts: the intersection of the rooms, the minima of the ceilings and angles. -/
theorem positiveAnalyticCore_of_parts {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    (negative : NegativeCore D continuation) (inside : InsideCore D continuation) :
    PositiveAnalyticCore D continuation := by
  intro through positive branches request germ
  obtain ⟨roomN, openN, germN, afterN⟩ := negative positive (zeroPrefixPruned_of_branches branches) request germ
  obtain ⟨roomI, openI, germI, afterI⟩ := inside through positive branches request germ
  refine ⟨roomN ∩ roomI, openN.inter openI, ⟨germN, germI⟩, fun asked => ?_⟩
  obtain ⟨JN, wordsN⟩ := afterN asked
  obtain ⟨JI, leadI, wordsI⟩ := afterI asked
  refine ⟨max JN JI, leadI, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lowerN, boundN⟩ :=
    wordsN words keeps inside ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
  obtain ⟨lowerI, boundI⟩ :=
    wordsI words keeps inside ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor)
  refine ⟨max lowerN lowerI, fun bound => ?_⟩
  obtain ⟨ceilN, posN, laterN⟩ := boundN bound
  obtain ⟨ceilI, posI, laterI⟩ := boundI bound
  refine ⟨fun j => min (ceilN j) (ceilI j), fun j => lt_min (posN j) (posI j),
    fun request' before retained joinGaps => ?_⟩
  obtain ⟨angleN, gapN, angleNpos, gapNpos, serveN⟩ :=
    laterN request' before (fun j hj => (retained j hj).trans (min_le_left _ _)) joinGaps
  obtain ⟨angleI, angleIpos, serveI⟩ :=
    laterI request' before (fun j hj => (retained j hj).trans (min_le_right _ _)) joinGaps
  refine ⟨min angleN angleI, gapN, lt_min angleNpos angleIpos,
    gapNpos, ?_⟩
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels ι A seed
    covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets
  exact ⟨serveN demand Q refines ready working jetBound taylorBound (closed.trans inter_subset_left)
      ((le_max_left _ _).trans side) (fun j hj => (angles j hj).trans (min_le_left _ _))
      coefficients agree labels ι A seed covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO
      cuts atTargets,
    serveI demand Q refines ready working jetBound taylorBound (closed.trans inter_subset_right)
      ((le_max_right _ _).trans side) (fun j hj => (angles j hj).trans (min_le_right _ _))
      coefficients agree labels ι A seed covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO
      cuts atTargets⟩

/-- A configuration of the core for one room and one choice of words: a request which agrees with the words before
the ceiling, with a gap transition at every retained join; a ready input whose working request works for it, with its
orders at most a bound; a family in the rooms with the
hypotheses of the core; and an admitted response. -/
structure CoreConfiguration (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) where
  request' : PacketRequest m n k b
  before : words.SameBeforeCeiling request'
  joinGaps : GapTransitionsAtJoins request'
  demand : PacketRequest m n k b
  Q : PacketRequest m n k b
  refines : request'.RefinesExceptAngles demand
  ready : continuation.ready demand Q
  working : request'.Refines (D.plan Q).working
  bound : ℕ
  jetBound : (D.plan Q).working.jetOrder ≤ bound
  taylorBound : (D.plan Q).working.taylorOrder ≤ bound
  closed : closure (D.plan Q).working.ordinary.larger ⊆ room
  backstep : request'.backstep ≤ (D.plan Q).working.backstep
  coefficients : ∀ sign, closure (D.plan Q).working.ordinary.larger ⊆ (C.coefficient sign 0).domain
  agree : EqOn (C.coefficient true 0).value (C.coefficient false 0).value
    (closure (D.plan Q).working.ordinary.larger)
  labels : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ (D.plan Q).working.labels
  ι : Type
  A : ControlledPacketTests F b (D.plan Q).working ι
  seed : ∀ i, PacketFlagEvaluation C (A.test i)
  covers : A.Covers (D.plan Q).comparisons
  angular : A.InAngularRooms
  carried : D.carrier.Carries A
  cap : Blueprint.FamilyCapControl A.test
  rooms : continuation.rooms.familyRoom Q ι A
  taylor : OrdinaryTaylorControl A (D.plan Q).working.taylorOrder
  rateGap : ∀ e ∈ A.threshold.comparisons, RateGapExpression e.1
  O : FlagPacketResponse A seed
  keeps : O.KeepsJoins
  accepts : continuation.evaluations.accepts Q ι O.family O.evaluation
  roomsO : continuation.rooms.familyRoom Q ι O.family
  taylorO : Nonempty (OrdinaryTaylorControl O.family (D.plan Q).working.taylorOrder)
  cuts : PlannedCuts (D.plan Q) O
  atTargets : ∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far

namespace CoreConfiguration

variable {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- The retained angles of the request and the other angles of the working request are below `x`. -/
def AnglesBelow (c : CoreConfiguration D continuation room words) (x : ℝ) : Prop :=
  (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ x) ∧
    ∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ x

/-- A point of a configuration where a deleted child is read: a member, a selected zero-prefix transition of the
working request, a word of the request and a point of the fringe of the band. -/
structure Point (c : CoreConfiguration D continuation room words) where
  i : c.ι
  t : TransitionRequest m
  ht : t ∈ (D.plan c.Q).working.transitions
  selected : t ∈ c.request'.transitions ∨ t.budget ≤ 1
  zero : t.prefixValues = 0
  word : List (ComplexDerivativeSlot (n + k))
  hword : word ∈ c.request'.derivatives
  z : ℂ
  hz : z ∈ ((c.O.family.test i).geometry.room t.sign t.band).fringe

/-- The deleted children at a point are bounded with the constant `K` against the budget. -/
def Bound (c : CoreConfiguration D continuation room words) (K : ℝ) (p : c.Point) : Prop :=
  ∑ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms.filter (· < 0),
      ‖transitionChildJet (c.O.evaluation p.i) p.t a p.word p.z‖ ≤
    K * Real.exp (-p.t.budget *
      (((c.O.family.test p.i).geometry.determination p.t.sign p.t.band).scale p.t.band p.z).re)

end CoreConfiguration

/-- The sequence statement of the deleted children for one room and one choice of words: for one level chosen for each
configuration, along every sequence of configurations whose angles are below `1 / (q + 1)` and of their points ready
at the levels `level (c q) q`, the deleted children are bounded with one constant eventually. The level absorbs the
constants of each family. Source: `03-separation.tex:1335–1354`; `04-calculus.tex:505–558`. -/
def NegativeSequences (D : PacketData C) (continuation : RoomComplexPathSupply C D) (room : Set (ComplexSpace n))
    (words : PacketRequest m n k b) : Prop :=
  ∃ level : CoreConfiguration D continuation room words → ℕ → ℕ,
    ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point),
      (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
      (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (level (c q) q)) (p q).i
        (p q).z) →
      ∃ K : ℝ, ∀ᶠ q in atTop, (c q).Bound K (p q)

/-- The part of the analytic core on the deleted children, from the sequence statement for one room about the
ordinary point and every choice of words, by contradiction over the angles. The ceiling of the other
angles is the ceiling of the retained ones, and the ceiling of the budgets of new gap transitions is `1`.
Source: `03-separation.tex:1096–1110,1335–1354`; `04-calculus.tex:103–109,417–425,494–558`. -/
theorem negativeCore_of_sequences {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    (sequences : ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
        ∀ words : PacketRequest m n k b, KeepsLabels request words →
          NegativeSequences D continuation room words) :
    NegativeCore D continuation := by
  intro _ _ request germ
  obtain ⟨room, roomOpen, roomGerm, serve⟩ := sequences request germ
  refine ⟨room, roomOpen, roomGerm, fun _ => ⟨0, fun words keeps _ _ _ => ⟨0, fun bound => ?_⟩⟩⟩
  obtain ⟨level, along⟩ := serve words keeps
  obtain ⟨ceiling, pos, uniform⟩ := ceiling_of_sequences_at
    (Cfg := CoreConfiguration D continuation room words) (Pt := CoreConfiguration.Point)
    (fun x c => c.AnglesBelow x)
    (fun c q p => ForwardTarget c.A (rateGapLevelThreshold m q) p.i p.z)
    (fun c K p => c.Bound K p)
    (fun c K K' p hK bound => bound.trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le))
    level along
  refine ⟨fun _ => ceiling, fun _ => pos, fun request' before retained joinGaps =>
    ⟨ceiling, 1, pos, one_pos, ?_⟩⟩
  intro demand Q W refines ready working jetBound taylorBound closed _ angles coefficients agree labels ι A seed
    covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets
  let c : CoreConfiguration D continuation room words :=
    { request' := request', before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed, backstep := working.2.2.2.2.2.2.2.2.2.2.1,
      coefficients := coefficients,
      agree := agree, labels := labels, ι := ι, A := A, seed := seed, covers := covers, angular := angular,
      carried := carried, cap := cap, rooms := rooms, taylor := taylor, rateGap := rateGap, O := O,
      keeps := keepsO, accepts := accepts, roomsO := roomsO, taylorO := taylorO, cuts := cuts, atTargets := atTargets }
  obtain ⟨K, q₀, bound⟩ := uniform c ⟨retained, angles⟩
  refine ⟨max K 0, rateGapLevelThreshold m q₀, le_max_right _ _, rateGapLevelThreshold_commonFar A q₀,
    fun i t ht sel zero word hword z hz target => ?_⟩
  exact (bound ⟨i, t, ht, sel, zero, word, hword, z, hz⟩ target).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- The children of the zero prefixes below one bound are bounded below. -/
theorem exists_negative_children_floor (C : PacketCore Tag F n b) (B : ℝ) :
    ∃ floor : ℝ, 0 ≤ floor ∧ ∀ sign (j : Fin m) (a : ℝ), a ∈ C.tree.children sign j 0 → a ≤ B → -floor ≤ a := by
  classical
  let X : Finset ℝ := Finset.univ.biUnion fun sj : Bool × Fin m =>
    ((C.tree.children_left_finite sj.1 sj.2 0 B).toFinset).image (fun a => -a)
  have member : ∀ sign (j : Fin m) (a : ℝ), a ∈ C.tree.children sign j 0 → a ≤ B → -a ∈ X := by
    intro sign j a child le
    exact Finset.mem_biUnion.mpr ⟨(sign, j), Finset.mem_univ _,
      Finset.mem_image.mpr ⟨a, (Set.Finite.mem_toFinset _).mpr ⟨child, le⟩, rfl⟩⟩
  refine ⟨(insert 0 X).sup' (Finset.insert_nonempty 0 X) id,
    Finset.le_sup' (f := id) (Finset.mem_insert_self 0 X), fun sign j a child le => ?_⟩
  have h1 : -a ≤ (insert 0 X).sup' (Finset.insert_nonempty 0 X) id :=
    Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (member sign j a child le))
  linarith

/-- The deleted exponents of all configurations for one choice of words have one floor: the planned terms are children
of the zero prefixes below one more than the budget, and the selected budgets are those of the transitions of the
words or at most `1`. Source: `03-separation.tex:132–147`; `04-calculus.tex:494–537`. -/
theorem CoreConfiguration.negative_floor {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {room : Set (ComplexSpace n)} (words : PacketRequest m n k b) :
    ∃ floor : ℝ, 0 ≤ floor ∧ ∀ (c : CoreConfiguration D continuation room words) (p : c.Point),
      ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, -floor ≤ a := by
  set Bmax : ℝ := max 1 ((words.transitions.map (·.budget)).foldr max 0) with hBmax
  obtain ⟨floor, hfloor, below⟩ := exists_negative_children_floor C (Bmax + 1)
  refine ⟨floor, hfloor, fun c p a ha => ?_⟩
  obtain ⟨child, _⟩ := (((D.plan c.Q).truncation p.t p.ht).exact_terms a).mp ha
  have lt := (D.plan c.Q).truncation_terms p.t p.ht a ha
  have budget : p.t.budget ≤ Bmax := by
    rcases p.selected with mem | small
    · rw [c.before.transitions] at mem
      exact (le_foldr_max _ _ (List.mem_map.mpr ⟨p.t, mem, rfl⟩)).trans (le_max_right _ _)
    · exact small.trans (le_max_left _ _)
  have zero := p.zero
  rw [zero] at child
  have hB : max 0 p.t.budget ≤ Bmax := max_le ((zero_le_one).trans (le_max_left _ _)) budget
  exact below p.t.sign p.t.band a child (by linarith)

#print axioms CoreConfiguration.negative_floor
#print axioms positiveAnalyticCore_of_parts
#print axioms negativeCore_of_sequences

end Hilbert16.CleanRoom
