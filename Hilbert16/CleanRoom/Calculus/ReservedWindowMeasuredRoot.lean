import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.RecedingWindowLabelResponse
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredChain
import Hilbert16.CleanRoom.Calculus.ReservedWindowRoot
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The measured first-negative read from a certified root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {R₀ R W W' : PacketRequest m n k b} {ι : Type}

/-- Read an earlier label from the joinless selected root of a
first-negative exponent. The measured chain stays on its actual
continued answers. Source: `03-separation.tex:91–112,1211–1287,1335–1427`;
`04-calculus.tex:40–77,504–532`. -/
theorem WindowChildResponses.readNegativeChild_atRoot
    (reply : WindowChildResponses D V near growth)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (fits : ChainRootFitsAt C R₀ ν)
    (payment : PaysFiniteRequest (firstLeafRootRequest F R₀ (exponentCoordinates m ν)) R)
    (joinless : R.retainedJoins = ∅)
    {p : Fin m} (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (S : ControlledHistoryFamily D R) (certified : D.uniform_forward_anchors.certified R S)
    (held : WindowTrackedFamily V near growth S.family S.evaluation)
    (exactS : S.Exact) (clock : ClockValuesAtMost S.family.threshold 0) :
    ∃ lead angle weight decay : ℝ, 0 < angle ∧ 0 < decay ∧
      Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp lead angle weight 2 decay) := by
  let ell := exponentCoordinates m ν
  obtain ⟨coupling, _, _, _⟩ := exists_uniform_root_coupling_on_bounds (D := D) payment.refines joinless S exactS
  have width : (2 : ℝ) ≤ R.collarWindowConstant := (le_max_right _ _).trans payment.collar
  let root : TerminalWorkingPrefix D C.firstBand ell := ⟨R, S, coupling, width, certified⟩
  have inside : R.ordinary.larger ⊆ R₀.ordinary.larger := payment.refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  have first : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  exact reply.readNegativeChild ν fits (earlier_zeroSubtree_of_firstNegative positive negative)
    hp c hc first root inside held exactS clock (CofinalRoomAdvance.refl S)

/-- The measured first-negative value estimate on a paired response.
The exact cofinal seed is supplied with its point comparison and
the uniform buffer, then the earlier-child read is selected on that seed.
Source: `03-separation.tex:1211–1287,1335–1427`; `04-calculus.tex:42–77,504–532`. -/
theorem WindowChildResponses.labelValueDecay_of_certified_root
    (reply : WindowChildResponses D V near growth)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (fits : ChainRootFitsAt C R₀ ν)
    (payment : PaysFiniteRequest (firstLeafRootRequest F R₀ (exponentCoordinates m ν)) R)
    (joinless : R.retainedJoins = ∅)
    (p : Fin m) (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (B : ControlledPacketTests F b W' ι) (E : ∀ i, PacketEvaluation C (B.test i))
    (same : ∀ i, (A.test i).SameInputs (B.test i)) (liftEq : ∀ i, marks i = (E i).lift)
    (H₀ : RateThreshold m) (sign : Bool)
    (domains : ∀ i, ((B.test i).geometry.room sign p).domain ⊆ ((A.test i).geometry.room sign p).domain)
    (sides : ∀ i u, ((B.test i).geometry.room sign p).start < u →
      ((A.test i).geometry.room sign p).start < u →
      ((B.test i).geometry.room sign p).side u = ((A.test i).geometry.room sign p).side u)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
      Tendsto (fun q => (z q).re - ((A.test (i q)).workingAnchor - W.backstep)) atTop atTop →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R), StrictMono ψ ∧
        D.uniform_forward_anchors.certified R S ∧ WindowTrackedFamily V near growth S.family S.evaluation ∧
        S.Exact ∧ ClockValuesAtMost S.family.threshold 0 ∧
        (∃ buffer : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ buffer) ∧
        Tendsto (fun q => (z (ψ q)).re - (S.family.test q).workingAnchor) atTop atTop ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (marks (i (ψ q))) (S.family.test q) (S.evaluation q)
          sign p (z (ψ q)))
    (covers : ∀ i, (B.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom B E sign p
      (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) 2 (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
      (leafThreshold H₀ q) (fun i => (A.test i).workingAnchor - W.backstep) (q : ℝ) := by
  let Seed (S : ControlledHistoryFamily D R) : Prop :=
    D.uniform_forward_anchors.certified R S ∧ WindowTrackedFamily V near growth S.family S.evaluation ∧
      S.Exact ∧ ClockValuesAtMost S.family.threshold 0
  refine labelValueDecayInnerPastPower_of_receding_workingCut_paired Seed A marks B E same liftEq H₀
    sign p (exponentCoordinates m ν) c hp 2 le_rfl domains sides ?_ ?_ covers
  · intro i z room height side recedes levels
    obtain ⟨ψ, S, mono, cert, held, exactS, clock, buffer, behind, read⟩ :=
      through i z room height side recedes levels
    exact ⟨ψ, S, mono, ⟨cert, held, exactS, clock⟩, buffer, behind, read⟩
  · intro S h
    obtain ⟨cert, held, exactS, clock⟩ := h
    exact reply.readNegativeChild_atRoot positive ν negative fits payment joinless hp c hc S cert held exactS clock

#print axioms WindowChildResponses.readNegativeChild_atRoot
#print axioms WindowChildResponses.labelValueDecay_of_certified_root

end Hilbert16.CleanRoom.JointGrowth
