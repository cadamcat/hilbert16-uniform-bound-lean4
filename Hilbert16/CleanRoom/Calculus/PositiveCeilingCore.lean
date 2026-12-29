import Hilbert16.CleanRoom.Calculus.PositiveAngularAssembly
import Hilbert16.CleanRoom.Calculus.PositiveZeroPackets
import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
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

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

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

end Hilbert16.CleanRoom
