import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Restricting packet families to later angular starts -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Exact retained data when only angular starts and the working anchor move.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
structure PacketTestStartRestriction (T U : PacketTest F n b R) (s a : ℝ) : Prop where
  /-- The same path serves every later request. Source: 03-separation.tex:108–112. -/
  path : U.path = T.path
  /-- Ordinary values and their domains are retained. Source: 04-calculus.tex:46–77. -/
  ordinary : U.ordinary = T.ordinary
  /-- The new working anchor is prescribed. Source: 04-calculus.tex:46–54. -/
  anchor : U.workingAnchor = a
  /-- All independent inputs agree globally. Source: 04-calculus.tex:93–109. -/
  input : U.input = T.input
  /-- The common angular start is prescribed. Source: 03-separation.tex:108–112. -/
  start : U.geometry.commonStart = s
  /-- Lateral determinations are retained. Source: 03-separation.tex:106–109. -/
  determination : HEq U.geometry.determination T.geometry.determination
  /-- Side defining functions are retained. Source: 03-separation.tex:132–147. -/
  sideDefining : U.geometry.sideDefining = T.geometry.sideDefining
  /-- The selected side weight is retained. Source: 03-separation.tex:142–147. -/
  sideWeight : U.geometry.sideWeight = T.geometry.sideWeight
  /-- The side exponent is retained. Source: 03-separation.tex:132–147. -/
  sidePower : U.geometry.sidePower = T.geometry.sidePower
  /-- Selected joins keep their precision. Source: 03-separation.tex:197–204. -/
  epsilon : U.geometry.epsilon = T.geometry.epsilon
  /-- Uniform geometry constants are retained. Source: 04-calculus.tex:46–54. -/
  constant : U.geometry.constant = T.geometry.constant
  /-- Common error moduli are retained. Source: 04-calculus.tex:50–56. -/
  error : U.geometry.error = T.geometry.error
  /-- The finite jet order is retained. Source: 04-calculus.tex:49–52. -/
  jetOrder : U.geometry.jetOrder = T.geometry.jetOrder
  /-- Logarithmic powers are retained. Source: 04-calculus.tex:50–54. -/
  polylogPower : U.geometry.polylogPower = T.geometry.polylogPower
  /-- Buffer powers are retained. Source: 03-separation.tex:142–147. -/
  bufferPower : U.geometry.bufferPower = T.geometry.bufferPower
  /-- Every contour and width is unchanged. Source: 03-separation.tex:106–112. -/
  rooms : ∀ sign j,
    (U.geometry.room sign j).lower = (T.geometry.room sign j).lower ∧
    (U.geometry.room sign j).good = (T.geometry.room sign j).good ∧
    (U.geometry.room sign j).side = (T.geometry.room sign j).side ∧
    (U.geometry.room sign j).upper = (T.geometry.room sign j).upper ∧
    (U.geometry.room sign j).collarWidth = (T.geometry.room sign j).collarWidth ∧
    (U.geometry.room sign j).sideWidth = (T.geometry.room sign j).sideWidth
  /-- Full bands are cut only on the left. Source: 03-separation.tex:108–112. -/
  domains : ∀ sign j, (U.geometry.room sign j).domain =
    (T.geometry.room sign j).domain ∩ {z | s < z.re}
  /-- Join collars are cut only on the left. Source: 03-separation.tex:197–204. -/
  collars : ∀ sign j, (U.geometry.room sign j).collar =
    (T.geometry.room sign j).collar ∩ {z | s < z.re}
  /-- Fringes are cut only on the left. Source: 03-separation.tex:132–147. -/
  fringes : ∀ sign j, (U.geometry.room sign j).fringe =
    (T.geometry.room sign j).fringe ∩ {z | s < z.re}

/-- The restricted owner regions lie in the original ones: rooms are cut only on the left and
sides are retained. Source: 03-separation.tex:108–147. -/
theorem PacketTestStartRestriction.ownerRegion_subset {T U : PacketTest F n b R} {s a : ℝ}
    (cut : PacketTestStartRestriction T U s a) (sign : Bool) (j : Fin m) (r : PacketRegion) :
    U.ownerRegion sign j r ⊆ T.ownerRegion sign j r := by
  intro z hz
  cases r with
  | band =>
    change z ∈ (U.geometry.room sign j).belowSide at hz
    change z ∈ (T.geometry.room sign j).belowSide
    have hd := hz.1
    rw [cut.domains sign j] at hd
    refine ⟨hd.1, ?_⟩
    have h := hz.2
    rwa [(cut.rooms sign j).2.2.1] at h
  | collar =>
    change z ∈ (U.geometry.room sign j).collar at hz
    rw [cut.collars sign j] at hz
    exact hz.1
  | fringe =>
    change z ∈ (U.geometry.room sign j).fringe at hz
    rw [cut.fringes sign j] at hz
    exact hz.1

/-- A restriction retains one family's complete numerical controls.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
structure ControlledPacketStartRestriction (A : ControlledPacketTests F b R ι)
    (s a : ι → ℝ) where
  /-- The restricted family. Source: 04-calculus.tex:46–54. -/
  family : ControlledPacketTests F b R ι
  /-- Each member uses precisely the prescribed cut. Source: 03-separation.tex:108–112. -/
  tests : ∀ i, PacketTestStartRestriction (A.test i) (family.test i) (s i) (a i)
  /-- Ordinary bounds remain common. Source: 04-calculus.tex:49–52. -/
  commonBound : family.commonBound = A.commonBound
  /-- Small-jet moduli remain common. Source: 04-calculus.tex:54–56. -/
  smallJets : family.smallJets = A.smallJets
  /-- The finite numerical comparisons are unchanged. Source: 04-calculus.tex:63–70. -/
  threshold : family.threshold = A.threshold
  /-- The old background realizations are retained. Source: 03-separation.tex:106–109. -/
  backgrounds : family.backgroundControl = A.backgroundControl
  /-- The flag error modulus is unchanged. Source: 04-calculus.tex:50–54. -/
  geometry_error : family.geometry_error = A.geometry_error

/-- Evaluation data agree globally; only band-dependent domains shrink.
Source: 03-separation.tex:106–112; 04-calculus.tex:93–122. -/
structure PacketStartEvaluationAgreement {T U : PacketTest F n b R}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C U) : Prop where
  /-- Raw atlas domains are retained. Source: 04-calculus.tex:108–122. -/
  domains : E'.domain = E.domain
  /-- Background atlas domains are retained. Source: 04-calculus.tex:141–158. -/
  backgroundRawDomains : E'.backgroundRawDomain = E.backgroundRawDomain
  /-- Cutoff domains are retained. Source: 03-separation.tex:174–204. -/
  cutoffDomains : E'.cutoffDomain = E.cutoffDomain
  /-- Lateral lifts are retained. Source: 03-separation.tex:106–109. -/
  lifts : E'.lift = E.lift
  /-- Every ambient representative has the same lift. Source: 04-calculus.tex:108–122. -/
  atom_lifts : ∀ atom : PacketAtom C, (atom.evaluation E').lift = (atom.evaluation E).lift
  /-- Every independent jet is retained as a function. Source: 04-calculus.tex:101–109. -/
  atom_jets : ∀ atom : PacketAtom C, (atom.evaluation E').jet = (atom.evaluation E).jet

/-- Supported source restriction, with all quantitative data retained.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127. -/
structure PacketSourceStartRestriction {T U : PacketTest F n b R}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U} {sign : Bool} {j : Fin m}
    {H H' : RateThreshold m} (S : PacketSource E sign j H)
    (S' : PacketSource E' sign j H') (s : ℝ) : Prop where
  /-- Cutoff and selected-join mechanisms are retained. Source: 03-separation.tex:174–204. -/
  mechanism : S'.mechanism = S.mechanism
  /-- Only the portion beyond the new start remains. Source: 03-separation.tex:108–112. -/
  value : ∀ z, S'.value z = if s < z.re then S.value z else 0
  /-- Source costs are retained. Source: 03-separation.tex:187–204. -/
  cost : S'.cost = S.cost
  /-- Positive cost comparisons are retained. Source: 04-calculus.tex:101–127. -/
  costLower : S'.costLower = S.costLower
  /-- Uniform prefactors are retained. Source: 04-calculus.tex:59–62. -/
  prefactor : S'.prefactor = S.prefactor
  /-- Positive precision is retained. Source: 04-calculus.tex:59–62. -/
  precision : S'.precision = S.precision

/-- Restriction of one decomposition without adding or deleting list entries.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
structure StartRestrictedSourceDecomposition {T U : PacketTest F n b R}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U} {sign : Bool} {j : Fin m}
    {atom : PacketAtom C} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E sign j atom word direction H) (s : ℝ) where
  /-- The same defect on the smaller band. Source: 04-calculus.tex:101–127. -/
  decomposition : SourceDecomposition E' sign j atom word direction H
  /-- The source count is unchanged. Source: 04-calculus.tex:59–62. -/
  count : decomposition.count = D.count
  /-- The indexed terms keep all quantitative data. Source: 03-separation.tex:174–204. -/
  terms : ∀ q : Fin decomposition.count,
    PacketSourceStartRestriction (D.source (Fin.cast count q)) (decomposition.source q) s

/-- Full uniform estimates on a start restriction, with the old source list.
Source: 03-separation.tex:91–112,132–205; 04-calculus.tex:46–77,101–158. -/
structure StartRestrictedUniformBounds {A : ControlledPacketTests F b R ι}
    {s a : ι → ℝ} (Q : ControlledPacketStartRestriction A s a)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (E' : ∀ i, PacketEvaluation C (Q.family.test i)) (B : UniformPacketBounds A E) where
  /-- Restricted uniform estimates. Source: 04-calculus.tex:59–70. -/
  bounds : UniformPacketBounds Q.family E'
  /-- The common growth constant is retained. Source: 03-separation.tex:91–105. -/
  constant : bounds.constant = B.constant
  /-- The numerical threshold is retained. Source: 04-calculus.tex:63–70. -/
  threshold : bounds.threshold = B.threshold
  /-- Join precision is retained. Source: 03-separation.tex:197–204. -/
  joinPrecision : bounds.joinPrecision = B.joinPrecision
  /-- Fringe precision is retained. Source: 03-separation.tex:132–147. -/
  fringePrecision : bounds.fringePrecision = B.fringePrecision
  /-- The common count ceiling is retained. Source: 04-calculus.tex:59–62. -/
  sourceCount : bounds.sourceCount = B.sourceCount
  /-- The common precision floor is retained. Source: 04-calculus.tex:59–62. -/
  sourcePrecision : bounds.sourcePrecision = B.sourcePrecision
  /-- Each defect retains its indexed list. Source: 03-separation.tex:174–205. -/
  counts : ∀ i sign j atom ha word hw direction,
    (bounds.sources i sign j atom ha word hw direction).count =
      (B.sources i sign j atom ha word hw direction).count
  /-- Every term is the corresponding old supported term. Source: 03-separation.tex:174–204. -/
  terms : ∀ i sign j atom ha word hw direction
      (q : Fin (bounds.sources i sign j atom ha word hw direction).count),
    PacketSourceStartRestriction
      ((B.sources i sign j atom ha word hw direction).source
        (Fin.cast (counts i sign j atom ha word hw direction) q))
      ((bounds.sources i sign j atom ha word hw direction).source q) (s i)
  /-- Each transition keeps its truncation, which the request fixes for each budget before the
  family. Source: 03-separation.tex:132–147; 04-calculus.tex:59–70. -/
  transition_truncation : ∀ t (ht : t ∈ R.transitions),
    (bounds.transition t ht).truncation = (B.transition t ht).truncation

/-- Differentiated bounds retain all source losses and join reserves.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
structure StartRestrictedDifferentiatedBounds {A : ControlledPacketTests F b R ι}
    {s a : ι → ℝ} {Q : ControlledPacketStartRestriction A s a}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C (Q.family.test i)} (B : DifferentiatedPacketBounds A E)
    (V : StartRestrictedUniformBounds Q E' B.toUniformPacketBounds) where
  /-- Differentiated estimates on the smaller bands. Source: 04-calculus.tex:101–127. -/
  bounds : DifferentiatedPacketBounds Q.family E'
  /-- The underlying sources are precisely the restricted list. Source: 03-separation.tex:174–205. -/
  uniform : bounds.toUniformPacketBounds = V.bounds
  /-- Every numerical loss certificate survives with the same level, constant and threshold.
  Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
  losses : ∀ (epsilon K : ℝ) (H : RateThreshold m),
    NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData epsilon K H →
      NumericalSourceLossBounds Q.family E' bounds.toUniformPacketBounds
        bounds.fixedSourceLossData epsilon K H
  /-- The normalization weight is retained. Source: 03-separation.tex:192–200. -/
  joinWeight : bounds.joinWeight = B.joinWeight
  /-- The reserved precision fraction is retained. Source: 04-calculus.tex:416–429. -/
  joinReserve : bounds.joinReserve = B.joinReserve
  /-- Each background transition keeps its truncation, which the request fixes for each budget
  before the family. Source: 03-separation.tex:132–147; 04-calculus.tex:407–452. -/
  background_truncation : ∀ l sign j t (ht : t ∈ R.transitions) matchAt,
    (bounds.background_transition l sign j t ht matchAt).truncation =
      (B.background_transition l sign j t ht matchAt).truncation

/-- All data needed to reuse an old state on later angular rooms.
Source: 03-separation.tex:108–112; 04-calculus.tex:46–77,1089–1144. -/
structure PacketFamilyStartRestriction (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (s a : ι → ℝ) where
  /-- Restrict the family member by member. Source: 03-separation.tex:108–112. -/
  controlled : ControlledPacketStartRestriction A s a
  /-- Retain evaluations along the same inputs. Source: 04-calculus.tex:93–122. -/
  evaluation : ∀ i, PacketEvaluation C (controlled.family.test i)
  /-- Retain every jet and lift. Source: 03-separation.tex:106–109; 04-calculus.tex:101–109. -/
  agreement : ∀ i, PacketStartEvaluationAgreement (E i) (evaluation i)
  /-- Retain uniform estimates and sources. Source: 04-calculus.tex:59–70,101–127. -/
  uniform : StartRestrictedUniformBounds controlled evaluation B.toUniformPacketBounds
  /-- Retain differentiated losses. Source: 03-separation.tex:187–204. -/
  differentiated : StartRestrictedDifferentiatedBounds B uniform
  /-- Every previously obtained label-growth bound survives. Source: 04-calculus.tex:288–304. -/
  growth : ∀ L K, PacketLabelGrowth A E L K → PacketLabelGrowth controlled.family evaluation L K

/-- Later starts and working anchors may be chosen independently for each
member; no uniform return time is asserted. Each later start is the prescribed backstep before
its later working anchor.
Source: 03-separation.tex:108–112; 04-calculus.tex:71–77. -/
def PacketStartRestrictionStatement (C : PacketCore Tag F n b) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (s a : ι → ℝ),
    (∀ i, (A.test i).geometry.commonStart ≤ s i) →
    (∀ i, (A.test i).workingAnchor ≤ a i) →
    (∀ i, s i = a i - R.backstep) → Nonempty (PacketFamilyStartRestriction A E B s a)

end Hilbert16.Blueprint
