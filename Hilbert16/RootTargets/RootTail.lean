import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.RootTargets.RootAnalytic
import Hilbert16.RootTargets.RootAnchor
import Hilbert16.RootTargets.RootAssembly
import Hilbert16.RootTargets.RootColumns
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootEnvelope
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootJoint
import Hilbert16.RootTargets.RootPlan
import Hilbert16.RootTargets.RootReindex
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootSupply
import Hilbert16.ZeroTargets.TargetSubseq
/-
Zero-root target families on a final tail.

The analytic package of the enlarged family is chosen once, before its far
thresholds are known. The anchor goodness of a member for that package
(backstep eligibility, narrowing start, a fractional anchor height, cut
regularity, left heights and the cut frontier) is required only on a final
tail. Restricting the enlarged family, its bounds, its uniform data, the
package and the selected coupling to that tail keeps every function, lift
and constant; the real targets are read along the composed index, and the
search, shape, anchor membership and height comparison follow member by
member.
Source: 03-separation.tex:807–817,888–898,1211–1287,1335–1407.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set Filter
open Hilbert16.Blueprint
open Hilbert16.ZeroTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

section Goodness

variable {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {E : ∀ q, PacketEvaluation C (A.test q)}
  {p : Fin m} {hp : p.val = 0}
  {B : DifferentiatedPacketBounds A E} {U : FirstBandUniformData A E B}

/-- Anchor goodness of one member for a fixed analytic package: backstep
eligibility for the growth threshold, a narrowing start before the anchor,
a positive anchor height dominating twice every left height on a
factor-four column, cut regularity, left heights and the cut frontier on
every column of the backstep window.
Source: 03-separation.tex:321–433,807–848,888–898. -/
structure RootProxyGoodAt (P : RootAnalyticPackage A E hp B U) (q : ℕ) :
    Prop where
  eligible : (A.test q).BackstepEligible P.growth.far.threshold
  narrow_start : (P.proxy.narrowing q).geometry.commonStart <
    (A.test q).workingAnchor
  anchor_positive : 0 < P.proxy.x q (((A.test q).workingAnchor : ℝ) : ℂ)
  fraction : ∀ col : ℝ, (A.test q).workingAnchor - R.backstep + 1 ≤ col →
    4 * (A.test q).path.referenceLog p col ≤
      (A.test q).path.referenceLog p (A.test q).workingAnchor →
    sSup (leftProxyHeights P.proxy q col) ≤
      (1 / 2 : ℝ) * P.proxy.x q (((A.test q).workingAnchor : ℝ) : ℂ)
  barrier_regular : ∀ left : ℝ, (A.test q).workingAnchor - R.backstep ≤ left →
    DiffContOnCl ℂ (P.proxy.barrier q) (P.proxy.domain q ∩ {w : ℂ | left < w.re})
  heights_bounded : ∀ col : ℝ, (A.test q).workingAnchor - R.backstep + 1 ≤ col →
    BddAbove (leftProxyHeights P.proxy q col)
  heights_nonempty : ∀ col : ℝ, (A.test q).workingAnchor - R.backstep + 1 ≤ col →
    (leftProxyHeights P.proxy q col).Nonempty
  height_nonnegative : ∀ col : ℝ, (A.test q).workingAnchor - R.backstep + 1 ≤ col →
    0 ≤ sSup (leftProxyHeights P.proxy q col)
  frontier : ∀ left : ℝ, (A.test q).workingAnchor - R.backstep + 1 ≤ left →
    ∀ z, z ∈ frontier (P.proxy.domain q ∩ {w : ℂ | left < w.re}) →
      z.re = left ∨ P.proxy.x q z = 0

/-- Goodness of a member transfers to the restricted package. -/
theorem RootProxyGoodAt.reindex {P : RootAnalyticPackage A E hp B U}
    {σ : ℕ → ℕ} {q : ℕ} (h : RootProxyGoodAt P (σ q)) :
    RootProxyGoodAt (reindexPackage P σ) q :=
  ⟨h.eligible, h.narrow_start, h.anchor_positive, h.fraction, h.barrier_regular,
    h.heights_bounded, h.heights_nonempty, h.height_nonnegative, h.frontier⟩

variable {P : RootAnalyticPackage A E hp B U}

/-- The column search from the cleared backstep and eligibility. -/
theorem rootSearchOfGood
    (K : ℝ) (hK : 0 < K)
    (hrate : ∀ q (j : Fin m) u, (A.test q).geometry.commonStart < u →
      (A.test q).path.referenceLog j u ≤ K * (A.test q).path.rate j u)
    (gap : K * Real.log 4 + R.safeIntervalLength + 1 ≤ R.backstep)
    (G : ∀ q, RootProxyGoodAt P q) :
    FirstBandColumnSearch A E hp B U P where
  gap := ⟨K, hK, hrate, gap⟩
  readiness := fun q u hu => by
    rw [Set.mem_Icc] at hu
    exact (G q).eligible.2 u (by linarith [hu.1])

theorem rootColumn_place (S : FirstBandColumnSearch A E hp B U P) (q : ℕ) :
    (A.test q).workingAnchor - R.backstep + 1 ≤ rootColumn S q :=
  (Set.mem_Icc.mp (rootColumn_spec S q).1).1

/-- The search-selected column has the factor-four reference gap. -/
theorem rootColumn_reference (S : FirstBandColumnSearch A E hp B U P)
    (q : ℕ) :
    4 * (A.test q).path.referenceLog p (rootColumn S q) ≤
      (A.test q).path.referenceLog p (A.test q).workingAnchor := by
  exact rootColumn_reference_gap S q

/-- The column shape at the search-selected column. -/
theorem rootShapeOfGood (S : FirstBandColumnSearch A E hp B U P)
    (G : ∀ q, RootProxyGoodAt P q) :
    FirstBandColumnShape A E hp B U P (rootColumn S) where
  barrier_regular := fun q => (G q).barrier_regular _ (by linarith [rootColumn_place S q])
  ready_forward := shape_ready_forward_of_eligible (rootColumn S)
    (fun q => by linarith [rootColumn_place S q]) (fun q => (G q).eligible)
  heights_bounded := fun q => (G q).heights_bounded _ (rootColumn_place S q)
  heights_nonempty := fun q => (G q).heights_nonempty _ (rootColumn_place S q)
  height_nonnegative := fun q => (G q).height_nonnegative _ (rootColumn_place S q)
  frontier := fun q z hz => (G q).frontier _ (rootColumn_place S q) z hz

/-- The strict left-height comparison at the search-selected column. -/
theorem rootBeyondOfGood (S : FirstBandColumnSearch A E hp B U P)
    (G : ∀ q, RootProxyGoodAt P q) (q : ℕ) :
    sSup (leftProxyHeights P.proxy q (rootColumn S q)) <
      P.proxy.x q (((A.test q).workingAnchor : ℝ) : ℂ) := by
  have h1 := (G q).fraction _ (rootColumn_place S q) (rootColumn_reference S q)
  have h2 := (G q).anchor_positive
  linarith

/-- The anchor lies in the narrowed true coupled domain. -/
theorem rootNarrowedOfGood (G : ∀ q, RootProxyGoodAt P q) (q : ℕ) :
    (((A.test q).workingAnchor : ℝ) : ℂ) ∈
      coupledDomain ((P.proxy.narrowing q).geometry) true p :=
  real_mem_coupled_domain _ true p _ (G q).narrow_start

end Goodness

section Tail

variable {D : PacketData C}
  {targets : PacketTargets C (D.plan (rootRequest D)).working}
  {S : RootAnchorSupply D targets} {J : RootJointFamily S}

/-- The enlarged family on the tail `q ↦ q + N`. -/
def rootTailFamily (J : RootJointFamily S) (N : ℕ) :
    ControlledPacketTests F b
      (J.Rq.withBackstep (jointTargetBackstep J) (jointTargetBackstep_le J)) ℕ :=
  (jointEnlargeFamily J).reindex (· + N)

/-- The enlarged evaluations on the tail. -/
def rootTailEvals (J : RootJointFamily S) (N : ℕ) :
    ∀ q, PacketEvaluation C ((rootTailFamily J N).test q) :=
  fun q => jointEnlargeEvals J (q + N)

/-- On the reindexed family the label is requested on both sides, so the
family bounds give the raw evaluation on the admitted first band.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77. -/
theorem rootTailRaw (En : RootEnlargedFamily J) (N : ℕ) :
    ∀ q sign z, z ∈ ((rootTailFamily J N).test q).admittedRegion
      (rootEnlargedRaised En).1.threshold sign C.firstBand .band →
      z ∈ (rootTailEvals J N q).domain sign (PacketLabel.root m) :=
  fun q => root_cover_of_bounds (rootEnlargedRaised En).1 C.firstBand_zero En.hlabel (q + N)

/-- The raised enlarged bounds on the tail. -/
def rootTailBounds (En : RootEnlargedFamily J) (N : ℕ) :
    DifferentiatedPacketBounds (rootTailFamily J N) (rootTailEvals J N) :=
  (rootEnlargedRaised En).1.onSubfamily (· + N)

/-- The raised uniform data on the tail. -/
def rootTailUniform (En : RootEnlargedFamily J) (N : ℕ) :
    FirstBandUniformData (rootTailFamily J N) (rootTailEvals J N)
      (rootTailBounds En N) :=
  reindexUniform (rootEnlargedRaised En).2 (· + N)

/-- The analytic package of the whole enlarged family, chosen once. -/
def rootEnlargedPackage (En : RootEnlargedFamily J) :
    RootAnalyticPackage (jointEnlargeFamily J) (jointEnlargeEvals J)
      C.firstBand_zero (rootEnlargedRaised En).1
      (rootEnlargedRaised En).2 :=
  rootAnalyticPackage (jointEnlargeFamily J) (jointEnlargeEvals J)
    C.firstBand_zero (rootEnlargedRaised En).1 (rootEnlargedRaised En).2

/-- That package restricted to the tail. -/
def rootTailPackage (En : RootEnlargedFamily J) (N : ℕ) :
    RootAnalyticPackage (rootTailFamily J N) (rootTailEvals J N)
      C.firstBand_zero (rootTailBounds En N)
      (rootTailUniform En N) :=
  reindexPackage (rootEnlargedPackage En) (· + N)

/-- Goodness on a final tail of the enlarged package gives goodness of
every member of the tail package. -/
theorem rootTailGood (En : RootEnlargedFamily J) (N : ℕ)
    (h : ∀ q, N ≤ q → RootProxyGoodAt (rootEnlargedPackage En) q) (q : ℕ) :
    RootProxyGoodAt (rootTailPackage En N) q :=
  RootProxyGoodAt.reindex (σ := (· + N)) (h (q + N) (Nat.le_add_left N q))

/-- The selected coupling of the enlarged family, restricted to the tail. -/
def rootTailSelected (En : RootEnlargedFamily J) (N : ℕ)
    {W : PacketPathSupply C D}
    (H : SelectedCoupledFamily W
      (rootCoupledFamily (jointEnlargeFamily J) (jointEnlargeEvals J)
        C.firstBand_zero En.hlabel (rootEnlargedRaised En).1)) :
    SelectedCoupledFamily W
      (rootCoupledFamily (rootTailFamily J N) (rootTailEvals J N)
        C.firstBand_zero En.hlabel (rootTailBounds En N)) :=
  reindexSelected H (· + N)

end Tail

variable {R : PacketRequest m n k b}

/-- Data that turn an anchor supply into a zero-root family on a final
tail: the joint family, its enlargement, the tail on which the enlarged
package is good, and a selected coupling of the tail family. -/
structure RootTailInputs (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (indices : ℕ → ℕ) where
  sub₀ : ℕ → ℕ
  sub_strict : StrictMono sub₀
  comp_strict : StrictMono (indices ∘ sub₀)
  supply : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T comp_strict))
  joint : RootJointFamily supply
  enlarged : RootEnlargedFamily joint
  tail : ℕ
  good : ∀ q, RootProxyGoodAt (rootTailPackage enlarged tail) q
  supply' : PacketPathSupply C D
  selected : SelectedCoupledFamily supply'
    (rootCoupledFamily (rootTailFamily joint tail) (rootTailEvals joint tail)
      C.firstBand_zero enlarged.hlabel (rootTailBounds enlarged tail))

/-- The zero-root family carried by these tail data. -/
def rootTailTargetFamily (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (indices : ℕ → ℕ)
    (H : RootTailInputs D R T indices) :
    ZeroRootTargetFamily C D T indices :=
  let S := H.supply
  let J := H.joint
  let En := H.enlarged
  let N := H.tail
  let A := rootTailFamily J N
  let E := rootTailEvals J N
  let B' := rootTailBounds En N
  let U' := rootTailUniform En N
  let P := rootTailPackage En N
  let search := rootSearchOfGood (P := P)
    J.rateConstant J.rateConstant_positive (fun q => En.rate_bound (q + N))
    En.backstep_cleared H.good
  let shape := rootShapeOfGood search H.good
  let tailIdx : ℕ → ℕ := fun q => J.idx (jointTailShift J (q + N))
  let subseq := fun q => H.sub₀ (S.tests.subsequence (tailIdx q))
  have htail : StrictMono tailIdx := by
    intro a c hac
    dsimp [tailIdx, jointTailShift]
    exact J.idx_strict (by omega)
  have hdom : ∀ q, (((A.test q).workingAnchor : ℝ) : ℂ) ∈
      (E q).domain true (PacketLabel.root m) := by
    intro q
    have hn := rootNarrowedOfGood H.good q
    have ready := P.proxy.ready q _ ⟨true, hn⟩
    have br : B'.threshold.Ready (A.test q).path (A.test q).workingAnchor :=
      P.proxy.far.packet_ready q _ ready
    have hr : (((A.test q).workingAnchor : ℝ) : ℂ) ∈
        ((A.test q).geometry.room true C.firstBand).domain := En.anchor_room (q + N) true
    refine rootTailRaw En N q true _ ⟨⟨hr, ?_⟩, ?_, br⟩
    · let room := (A.test q).geometry.room true C.firstBand
      have hs : room.start < (A.test q).workingAnchor := hr.1
      change signedHeight true ((A.test q).workingAnchor : ℂ) ≤ room.side (A.test q).workingAnchor
      rw [signedHeight, Complex.ofReal_im, mul_zero]
      linarith only [(room.ordered _ hs).2.1, (room.collar_small _ hs).1,
        room.collar_positive _ hs, room.side_positive _ hs]
    · exact sub_le_self _ (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).backstep_nonnegative
  have hanchor_input : ∀ q, (A.test q).input (A.test q).workingAnchor =
      fun j => (T.point ((indices ∘ H.sub₀) (S.tests.subsequence (tailIdx q))) j : ℂ) := by
    intro q
    have h1 : ((jointEnlargeFamily J).test (q + N)).input
        ((jointEnlargeFamily J).test (q + N)).workingAnchor =
        (S.tests.family.test (tailIdx q)).input
          (S.tests.family.test (tailIdx q)).workingAnchor := by
      rw [En.input_eq (q + N), En.anchor_eq (q + N)]
      rfl
    exact h1.trans (rootComapSupply_anchor_input D R T H.comp_strict S (tailIdx q))
  have hanchor_lift : ∀ q, (E q).lift true C.firstBand =
      T.lift ((indices ∘ H.sub₀) (S.tests.subsequence (tailIdx q))) := by
    intro q
    have h1 : (jointEnlargeEvals J (q + N)).lift true C.firstBand =
        (S.tests.evaluation (tailIdx q)).lift true C.firstBand := by
      rw [En.lift_eq (q + N)]
      rfl
    exact h1.trans (rootComapSupply_anchor_lift D R T H.comp_strict S (tailIdx q))
  have hcompIdx : StrictMono (fun q =>
      indices (H.sub₀ (S.tests.subsequence (tailIdx q)))) :=
    (H.comp_strict.comp S.tests.strictMono).comp htail
  let comap := targetsComap T hcompIdx
  have htargets' : ∀ q, (fun j => (comap.point q (Fin.castAdd k j) : ℂ)) ∈
      (J.Rq.withBackstep (jointTargetBackstep J)
        (jointTargetBackstep_le J)).ordinary.smaller :=
    fun q => En.target_room (q + N)
  let targets' : PacketTargets C (J.Rq.withBackstep (jointTargetBackstep J)
      (jointTargetBackstep_le J)) :=
    { comap with ordinary_range := htargets' }
  { subsequence := subseq
    strictMono := H.sub_strict.comp (S.tests.strictMono.comp htail)
    actual_indices := (H.comp_strict.comp S.tests.strictMono).comp htail
    request := J.Rq.withBackstep (jointTargetBackstep J)
      (jointTargetBackstep_le J)
    family := A
    evaluation := E
    supply := H.supply'
    coupled := rootCoupledFamily A E C.firstBand_zero En.hlabel B'
    selected := H.selected
    control := rootQuantitativeControl A E C.firstBand_zero B' U'
    sources := rootSourceEnvelope A E C.firstBand_zero B' U'
    proxy := P.proxy
    growth := P.growth
    ratios := P.ratios
    columns := rootLeftColumns search shape
    anchor_input := hanchor_input
    anchor_lift := hanchor_lift
    anchor_domain := fun q => ⟨true, rootNarrowedOfGood H.good q⟩
    after_left := fun q => rootColumn_lt_anchor search q
    beyond_height := rootBeyondOfGood search H.good
    target_value := fun q =>
      root_proxy_anchor_eq_actual C.firstBand_zero En.hlabel B' P.proxy
        targets' q q (hanchor_input q) (hanchor_lift q) (hdom q)
        (rootNarrowedOfGood H.good q) }

#print axioms rootSearchOfGood
#print axioms rootShapeOfGood
#print axioms rootBeyondOfGood
#print axioms rootTailGood
#print axioms rootTailTargetFamily

end Hilbert16.RootTargets
