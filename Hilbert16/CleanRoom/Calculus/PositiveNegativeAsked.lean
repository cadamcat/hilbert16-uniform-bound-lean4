import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveCeiling
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJoin
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveZeroPackets
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The deleted children with the asked demands

The part of the analytic core on the deleted children, with an order, a list of requests and the room chosen after the
asked words (as in the text of the replies): the working request asks the demands of the members of the list, and the
response grows on every request whose items the working request asks (`NegativeCoreAsked`). The former statement with
one room before the words gives it with the empty list (`NegativeCore.asked`).

The contradiction over the angles and the levels of the configurations go through for configurations with any property
kept along the sequences (`NegativeSequencesWith`, `NegativeChildSequencesJoinWith`, `ChildDecaySubsequencesJoinWith`):
the property only restricts the sequences read. With the property of asking the demands of the list and growing on the
asked requests this gives the part of the core with the demands (`negativeCoreAsked_of_subsequences`).
Source: `03-separation.tex:91–147,1096–1110,1335–1354`; `04-calculus.tex:103–109,417–425,494–558`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The part of the analytic core on the deleted negative children, with the order, a list of requests and the room
chosen after the asked words; the working request asks the demands of the members of the list and the response grows
on every request whose labels, uses, derivative words and transitions the working request asks.
Source: `04-calculus.tex:494–537`. -/
def NegativeCoreAsked (D : PacketData C) (continuation : RoomComplexPathSupply C D) : Prop :=
  C.tree.array.IsPositive → ZeroPrefixPruned C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)), IsOpen room ∧ complexify b ∈ room ∧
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
            (∀ e ∈ E, JointGrowth.DemandsIn e W) →
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
              A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
                continuation.evaluations.accepts Q ι O.family O.evaluation →
                continuation.rooms.familyRoom Q ι O.family →
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
                (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
                (∀ L : PacketRequest m n k b, L.labels ⊆ W.labels → (∀ u ∈ L.domainUses, u ∈ W.domainUses) →
                  L.derivatives ⊆ W.derivatives → (∀ t ∈ L.transitions, t ∈ W.transitions) → ∃ H : RateThreshold m,
                  (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
                  PacketLabelGrowthAt O.family O.evaluation L H (D.uniform_forward_anchors.growthBound L)) →
                NegativeChildrenSmall (D.plan Q) request'
                    (fun t => t ∈ request'.transitions ∨ t.budget ≤ gapBudget) O

/-- The part of the core on the deleted children with one room before the words gives it with the demands: the empty
list and the same room for every finite set of words. -/
theorem NegativeCore.asked {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    (h : NegativeCore D continuation) : NegativeCoreAsked D continuation := by
  intro positive branches request germ asked
  obtain ⟨room, roomOpen, roomGerm, afterRoom⟩ := h positive branches request germ
  obtain ⟨J, afterJ⟩ := afterRoom asked
  refine ⟨J, [], room, roomOpen, roomGerm, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨lower, afterLower⟩ := afterJ words keeps inside jet taylor
  refine ⟨lower, fun bound => ?_⟩
  obtain ⟨ceiling, positiveC, afterCeiling⟩ := afterLower bound
  refine ⟨ceiling, positiveC, fun request' before retained joinGaps => ?_⟩
  obtain ⟨angle, gapBudget, anglePos, gapPos, serve⟩ := afterCeiling request' before retained joinGaps
  refine ⟨angle, gapBudget, anglePos, gapPos, ?_⟩
  intro demand Q W refines ready working jetBound taylorBound closed side angles coefficients agree labels _ ι A seed
    covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets _
  exact serve demand Q refines ready working jetBound taylorBound closed side angles coefficients agree labels ι A seed
    covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets

variable {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- `NegativeSequences` along the sequences of configurations with a property. -/
def NegativeSequencesWith (D : PacketData C) (continuation : RoomComplexPathSupply C D) (room : Set (ComplexSpace n))
    (words : PacketRequest m n k b) (good : CoreConfiguration D continuation room words → Prop) : Prop :=
  ∃ level : CoreConfiguration D continuation room words → ℕ → ℕ,
    ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point), (∀ q, good (c q)) →
      (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
      (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (level (c q) q)) (p q).i
        (p q).z) →
      ∃ K : ℝ, ∀ᶠ q in atTop, (c q).Bound K (p q)

/-- The part of the analytic core on the deleted children with the demands, from the sequence statement for the
configurations which ask the demands of one list and grow on the asked requests, for one room and list after each
finite set of words, by contradiction over the angles.
Source: `03-separation.tex:1096–1110,1335–1354`; `04-calculus.tex:103–109,417–425,494–558`. -/
theorem negativeCoreAsked_of_sequences
    (sequences : ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
      ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
        (room : Set (ComplexSpace n)), IsOpen room ∧ complexify b ∈ room ∧
        ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
          J ≤ words.jetOrder → J ≤ words.taylorOrder →
          NegativeSequencesWith D continuation room words (fun c => c.Demands E ∧ c.Asked)) :
    NegativeCoreAsked D continuation := by
  intro _ _ request germ asked
  obtain ⟨J, E, room, roomOpen, roomGerm, serve⟩ := sequences request germ asked
  refine ⟨J, E, room, roomOpen, roomGerm, fun words keeps inside jet taylor => ⟨0, fun bound => ?_⟩⟩
  obtain ⟨level, along⟩ := serve words keeps inside jet taylor
  obtain ⟨ceiling, pos, uniform⟩ := ceiling_of_sequences_at
    (Cfg := CoreConfiguration D continuation room words) (Pt := CoreConfiguration.Point)
    (fun x c => c.AnglesBelow x ∧ c.Demands E ∧ c.Asked)
    (fun c q p => ForwardTarget c.A (rateGapLevelThreshold m q) p.i p.z)
    (fun c K p => c.Bound K p)
    (fun c K K' p hK bound => bound.trans
      (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le))
    level (fun c p good targets => along c p (fun q => (good q).2) (fun q => (good q).1) targets)
  refine ⟨fun _ => ceiling, fun _ => pos, fun request' before retained joinGaps =>
    ⟨ceiling, 1, pos, one_pos, ?_⟩⟩
  intro demand Q W refines ready working jetBound taylorBound closed _ angles coefficients agree labels demands ι A seed
    covers angular carried cap rooms taylor rateGap O keepsO accepts roomsO taylorO cuts atTargets askedO
  let c : CoreConfiguration D continuation room words :=
    { request' := request', before := before, joinGaps := joinGaps, demand := demand, Q := Q, refines := refines,
      ready := ready, working := working, bound := bound, jetBound := jetBound, taylorBound := taylorBound,
      closed := closed, backstep := working.2.2.2.2.2.2.2.2.2.2.1,
      coefficients := coefficients,
      agree := agree, labels := labels, ι := ι, A := A, seed := seed, covers := covers, angular := angular,
      carried := carried, cap := cap, rooms := rooms, taylor := taylor, rateGap := rateGap, O := O,
      keeps := keepsO, accepts := accepts, roomsO := roomsO, taylorO := taylorO, cuts := cuts, atTargets := atTargets }
  obtain ⟨K, q₀, bound⟩ := uniform c ⟨⟨retained, angles⟩, demands, askedO⟩
  refine ⟨max K 0, rateGapLevelThreshold m q₀, le_max_right _ _, rateGapLevelThreshold_commonFar A q₀,
    fun i t ht sel zero word hword z hz target => ?_⟩
  exact (bound ⟨i, t, ht, sel, zero, word, hword, z, hz⟩ target).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- `NegativeChildSequencesJoin` along the sequences of configurations with a property. -/
def NegativeChildSequencesJoinWith (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
    (good : CoreConfiguration D continuation room words → Prop) : Prop :=
  ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point), (∀ q, good (c q)) →
    (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
    (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q)) →
    (∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q)) →
    ∀ᶠ q in atTop, (c q).ChildrenNormalized (p q)

/-- `negativeSequences_of_childrenJoin` along the sequences of configurations with a property. -/
theorem negativeSequencesWith_of_childrenJoin {good : CoreConfiguration D continuation room words → Prop}
    (children : NegativeChildSequencesJoinWith D continuation room words good) :
    NegativeSequencesWith D continuation room words good := by
  classical
  choose q₀ hq₀ using fun c : CoreConfiguration D continuation room words => c.exists_level_bound
  choose q₁ hq₁ using fun c : CoreConfiguration D continuation room words => c.exists_level_scale
  choose q₂ hq₂ using fun c : CoreConfiguration D continuation room words => c.exists_level_join
  refine ⟨fun c q => max q (max (q₀ c) (max (q₁ c) (q₂ c))), fun c p goods angles targets => ⟨1, ?_⟩⟩
  have targets' : ∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i
      (p q).z := fun q =>
    ⟨(targets q).1, (targets q).2.1, rateGapLevelThreshold_ready_mono
      (by exact_mod_cast le_max_left q (max (q₀ (c q)) (max (q₁ (c q)) (q₂ (c q))))) (targets q).2.2⟩
  have scale : ∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q) := fun q =>
    hq₁ (c q) _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (p q) (targets q)
  have joins : ∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q) := fun q => by
    have h := hq₂ (c q) _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (p q) (targets q)
    refine le_trans ?_ h
    exact_mod_cast le_max_left q (max (q₀ (c q)) (max (q₁ (c q)) (q₂ (c q))))
  filter_upwards [children c p goods angles targets' scale joins] with q normalized
  exact hq₀ (c q) _ ((le_max_left _ _).trans (le_max_right _ _)) (p q) (targets q) normalized

/-- `ChildDecaySubsequencesJoin` along the sequences of configurations with a property (named premise). -/
def ChildDecaySubsequencesJoinWith (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
    (good : CoreConfiguration D continuation room words → Prop) : Prop :=
  ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point), (∀ q, good (c q)) →
    (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
    (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q)) →
    (∀ q : ℕ, (q : ℝ) ≤ (c q).joinAt (p q)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K c₀ : ℝ, 0 < K ∧ 0 < c₀ ∧
      ∀ᶠ q in atTop, ∀ a ∈ ((D.plan (c (ψ q)).Q).truncation (p (ψ q)).t (p (ψ q)).ht).terms, a < 0 →
        ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist (p (ψ q)).word →
          ‖(((c (ψ q)).O.evaluation (p (ψ q)).i).raw (p (ψ q)).t.sign
            (PacketLabel.child (p (ψ q)).t.band (p (ψ q)).t.prefixValues a)).jet u (p (ψ q)).z‖ ≤
            K * Real.exp (-c₀ * (c (ψ q)).joinAt (p (ψ q)))

/-- `negativeChildSequencesJoin_of_subsequences` along the sequences of configurations with a property. -/
theorem negativeChildSequencesJoinWith_of_subsequences {good : CoreConfiguration D continuation room words → Prop}
    (decay : ChildDecaySubsequencesJoinWith D continuation room words good) :
    NegativeChildSequencesJoinWith D continuation room words good := by
  intro c p goods angles targets scale joins
  refine eventually_of_further_subsequence (fun q => (c q).ChildrenNormalized (p q)) (fun φ hφ => ?_)
  have anglesφ : ∀ q : ℕ, (c (φ q)).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
    (angles (φ q)).mono (one_div_le_one_div_of_le (by positivity)
      (by have := hφ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
  have targetsφ : ∀ q : ℕ, ForwardTarget (c (φ q)).A (rateGapLevelThreshold m (q : ℝ))
      (p (φ q)).i (p (φ q)).z := fun q =>
    (targets (φ q)).level_mono (by exact_mod_cast hφ.id_le q)
  have joinsφ : ∀ q : ℕ, (q : ℝ) ≤ (c (φ q)).joinAt (p (φ q)) := fun q =>
    le_trans (by exact_mod_cast hφ.id_le q) (joins (φ q))
  obtain ⟨ψ, hψ, K, c₀, hK, hc, small⟩ :=
    decay (fun q => c (φ q)) (fun q => p (φ q)) (fun q => goods (φ q)) anglesφ targetsφ (fun q => scale (φ q)) joinsφ
  refine ⟨ψ, hψ, ?_⟩
  have anglesφψ : ∀ q : ℕ, (c (φ (ψ q))).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
    (anglesφ (ψ q)).mono (one_div_le_one_div_of_le (by positivity)
      (by have := hψ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
  have far : Tendsto (fun q => (c (φ (ψ q))).joinAt (p (φ (ψ q)))) atTop atTop :=
    tendsto_atTop_mono (fun q => le_trans (by exact_mod_cast hψ.id_le q) (joinsφ (ψ q)))
      tendsto_natCast_atTop_atTop
  exact eventually_normalized_of_decay (fun q => c (φ (ψ q))) (fun q => p (φ (ψ q))) anglesφψ
    (fun q => scale (φ (ψ q))) hK hc far small

/-- The part of the analytic core on the deleted children with the demands, from the decay of the deleted children
along subsequences of configurations which ask the demands of one list and grow on the asked requests.
Source: `03-separation.tex:1096–1110,1335–1354`; `04-calculus.tex:494–558`. -/
theorem negativeCoreAsked_of_subsequences
    (decay : ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
      ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
        (room : Set (ComplexSpace n)), IsOpen room ∧ complexify b ∈ room ∧
        ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
          J ≤ words.jetOrder → J ≤ words.taylorOrder →
          ChildDecaySubsequencesJoinWith D continuation room words (fun c => c.Demands E ∧ c.Asked)) :
    NegativeCoreAsked D continuation :=
  negativeCoreAsked_of_sequences fun request germ asked => by
    obtain ⟨J, E, room, roomOpen, roomGerm, serve⟩ := decay request germ asked
    exact ⟨J, E, room, roomOpen, roomGerm, fun words keeps inside jet taylor =>
      negativeSequencesWith_of_childrenJoin (negativeChildSequencesJoinWith_of_subsequences
        (serve words keeps inside jet taylor))⟩

#print axioms NegativeCoreAsked
#print axioms NegativeCore.asked
#print axioms NegativeSequencesWith
#print axioms negativeCoreAsked_of_sequences
#print axioms NegativeChildSequencesJoinWith
#print axioms negativeSequencesWith_of_childrenJoin
#print axioms ChildDecaySubsequencesJoinWith
#print axioms negativeChildSequencesJoinWith_of_subsequences
#print axioms negativeCoreAsked_of_subsequences

end Hilbert16.CleanRoom
