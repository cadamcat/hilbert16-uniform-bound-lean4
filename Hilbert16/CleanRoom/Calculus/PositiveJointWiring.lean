import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveFreeJoint
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveLimitJoint
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The part inside the contours on the joint route

The order of the choices: the asked words give the bound `L` of the word lengths; the growth exponent `G` is fixed by
`L` (`GrowthFixedByWords`); the free exponent `a` below every positive child of the zero prefixes is fixed by the
packets of the words (`exists_free_exponent`); the prefixed leaves are read at the exponents `(L' + 1) G`,
`a + (L' + 1) G` and `(L' + 1) G + 1` for the bounds `L' ≤ L`; one closed ball about the germ serves the terminal
families at all these leaves and the free leaves (`exists_jointLeaves_ball`); the joint transport into that ball gives
an open neighbourhood of the germ and thresholds (named premise `JointThrough`, from the datum certified through
points), and the room is that neighbourhood. The terminal families at the leaves are those at one distance `Lc` fixed
with `L` (`CappedTerminalWords`), and the joint transport at the width `Lc` asks the lead `Dfix + 2 max Lc 0`, so the
one lead is fixed with the asked words. Then the bounds, the limits and the free decay inside the contours hold
for every marked configuration (`insideBoundSequences_of_fixedPremises`, `insideLimitSequences_of_fixedPremises`,
`insideFreeSequences_of_fixedPremises`).
Source: `03-separation.tex:91–112,149–156,1094–1166,1211–1427`; `04-calculus.tex:494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The joint transport of the certified families of the derivative data into a ball (named premise, from the datum
certified through points): for every bound `L` on the word lengths and radius `r > 0`, an open neighbourhood `N` of the
germ, thresholds of the jet and Taylor orders, the side weight and the angles, and a distance `Dfix`, such that for
every width `Lc` every marked configuration within some controls, whose room lies in `N`, whose words are within `L`
and whose requests meet the thresholds has the joint transport of its words into the closed ball of radius `r` at the
points of lead at least `Dfix + 2 max Lc 0`, with the certified families at least `Lc` behind the points. -/
def JointThrough (D : PacketData C) (continuation : RoomComplexPathSupply C D) {hm : 0 < m}
    (Dc : DerivativeChain C hm) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ (L : ℕ) (r : ℝ), 0 < r →
  ∃ (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
    IsOpen N ∧ (fun j => (b j : ℂ)) ∈ N ∧ (∀ j, 0 < θ j) ∧
    ∀ (Lc : ℝ) (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
      (c : CoreConfiguration D continuation room words),
      room ⊆ N → c.Marked mark → c.Within → wordBound c.request' ≤ L →
      jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder →
      side ≤ (D.plan c.Q).working.minimumSideWeight →
      (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ θ j) →
      (∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
      JointCertifiedAlong c Dc (wordBound c.request') (Metric.closedBall (fun j => (b j : ℂ)) r)
        (Dfix + 2 * max Lc 0) Lc

def JointThroughUsing (mode : TerminalStripMode) (D : PacketData C) (continuation : RoomComplexPathSupply C D) {hm : 0 < m}
    (Dc : DerivativeChain C hm) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ (L : ℕ) (r : ℝ), 0 < r →
  ∃ (N : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (Dfix : ℝ),
    IsOpen N ∧ (fun j => (b j : ℂ)) ∈ N ∧ (∀ j, 0 < θ j) ∧
    ∀ (Lc : ℝ) (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
      (c : CoreConfiguration D continuation room words),
      room ⊆ N → c.Marked mark → mode.familyWithin c.A → wordBound c.request' ≤ L →
      jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder →
      side ≤ (D.plan c.Q).working.minimumSideWeight →
      (∀ j ∈ c.request'.retainedJoins, c.request'.maximumJoinEpsilon j ≤ θ j) →
      (∀ j, j ∉ c.request'.retainedJoins → (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
      JointCertifiedAlongUsing mode c Dc (wordBound c.request') (Metric.closedBall (fun j => (b j : ℂ)) r)
        (Dfix + 2 * max Lc 0) Lc

/-- The representatives fixed by the words (named premise): for every bound `L` on the word lengths a finite list `E` of
requests, an order and an open neighbourhood of the germ, such that every configuration whose words are within `L`, whose
working request asks the demands of the members of `E`, has at least that order and its larger room in the
neighbourhood, has the representatives read by the decay at every common far threshold at whose forward targets the
response covers its demands. -/
def RepsFixedByWords (D : PacketData C) (continuation : RoomComplexPathSupply C D) {hm : 0 < m}
    (Dc : DerivativeChain C hm) : Prop :=
  ∀ L : ℕ, ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)),
    IsOpen U ∧ complexify b ∈ U ∧
    ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D continuation room words)
      (far : RateThreshold m), wordBound c.request' ≤ L → c.Demands E → J ≤ (D.plan c.Q).working.jetOrder →
      J ≤ (D.plan c.Q).working.taylorOrder → (D.plan c.Q).working.ordinary.larger ⊆ U → CommonFar c.A far →
      (∀ i z, ForwardTarget c.A far i z →
        (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z) →
      BandRepReads c Dc far

/-- The read leaves grow with the set of exponents. -/
theorem readLeaves_mono {hm : 0 < m} {Dc : DerivativeChain C hm} {L : ℕ} {special : Set (Space m × ℝ)}
    {As Bs : Set ℝ} (h : As ⊆ Bs) : ReadLeaves Dc L special As ⊆ ReadLeaves Dc L special Bs := by
  rintro x ⟨hl, hs | ⟨sign, b', r, α, a, ha, rest⟩⟩
  · exact ⟨hl, Or.inl hs⟩
  · exact ⟨hl, Or.inr ⟨sign, b', r, α, a, h ha, rest⟩⟩

/-- The words of a configuration are within the total length of the asked words. -/
theorem CoreConfiguration.wordBound_le_asked {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {room : Set (ComplexSpace n)} {words : PacketRequest m n k b} (c : CoreConfiguration D continuation room words)
    {asked : Finset (List (ComplexDerivativeSlot (n + k)))} (inside : words.derivatives ⊆ asked) :
    wordBound c.request' ≤ asked.sum List.length := by
  unfold wordBound
  rw [c.before.derivatives]
  exact Finset.sum_le_sum_of_subset_of_nonneg inside fun _ _ _ => Nat.zero_le _

/-- Joint estimates inside the contours follow from the finite read leaves of the derivative packets.
The terminal families of those leaves share one distance `Lc`. A common ball serves their terminal
rooms, the representatives and the jets of the zero coefficient. The joint transport into that
ball gives the lead `Dfix + 2 max Lc 0` before the later request and its family controls. -/
theorem insideCoreMark_of_joint_finiteUsing {mode : TerminalStripMode} (hm : 0 < m) {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (chain : C.tree.array.IsPositive → DerivativeChain C hm)
    (capped : ∀ positive (L : ℕ) (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ L →
      ∀ ν : Retest.FlagExponent m, ∃ Lc : ℝ, CappedTerminalAtDistanceUsing mode ((chain positive).data w) ν Lc)
    (freeZero : ∀ positive, FreeZeroSubtrees (chain positive))
    (growth : ∀ positive, GrowthFixedByWords D continuation (chain positive))
    (reps : ∀ positive, RepsFixedByWords D continuation (chain positive))
    (joint : mode.through D mark → ∀ positive, JointThroughUsing mode D continuation (chain positive) mark)
    (coeffs : ∀ positive (L : ℕ), ∃ V : Set (ComplexSpace n), IsOpen V ∧ complexify b ∈ V ∧
      ZeroCoefficientJetsOn (chain positive) L V) :
    InsideCoreMarkUsing mode D continuation mark := by
  classical
  refine insideCoreMark_of_sequencesUsing (mode := mode) ?_
  intro through _ positive branches request germ asked
  set Dc := chain positive with hDc
  set L : ℕ := asked.sum List.length with hLdef
  obtain ⟨G, hG, hGrowth⟩ := growth positive L
  obtain ⟨a, ha, below⟩ := exists_free_exponent Dc L
  let leaves (L' : ℕ) : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) :=
    ReadLeaves Dc L' {((0 : Space m), (0 : ℝ))}
      {((L' : ℝ) + 1) * G, a + ((L' : ℝ) + 1) * G, ((L' : ℝ) + 1) * G + 1} ∪ FreeLeaves Dc L' a
  let allLeaves := ⋃ L' ∈ Set.Iic L, leaves L'
  have finite : allLeaves.Finite :=
    (Set.finite_Iic L).biUnion fun L' _ =>
      (finite_readLeaves Dc L' (Set.finite_singleton _) (Set.toFinite _)).union (finite_freeLeaves Dc L' a)
  have eachMargin : ∀ x ∈ allLeaves, ∃ s : ℝ,
      CappedTerminalAtDistanceUsing mode (Dc.data x.1) (exponentOfCoordinates m x.2.1) s := by
    intro x hx
    obtain ⟨L', hL', hx'⟩ := Set.mem_iUnion₂.mp hx
    have length : x.1.length ≤ L' := hx'.elim (fun h => h.1) (fun h => h.1)
    exact capped positive L x.1 (length.trans hL') _
  choose margin serves using eachMargin
  obtain ⟨Lc, upper⟩ := (finite.image (fun x => if h : x ∈ allLeaves then margin x h else 0)).bddAbove
  have commonMargin x (hx : x ∈ allLeaves) :
      CappedTerminalAtDistanceUsing mode (Dc.data x.1) (exponentOfCoordinates m x.2.1) Lc := by
    apply (serves x hx).mono
    have le := upper (Set.mem_image_of_mem (fun y => if h : y ∈ allLeaves then margin y h else 0) hx)
    simpa only [dif_pos hx] using le
  have each : ∀ L' : ℕ, L' ≤ L → ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ leaves L', ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc :=
    fun L' hL' => exists_jointLeaves_ball_atUsing (mode := mode) Dc (freeZero positive) L' ha
      (fun w hw => below w (hw.trans hL')) (Set.toFinite _) (fun x hx =>
        commonMargin x (Set.mem_iUnion₂.mpr ⟨L', hL', hx⟩))
  choose rad hrad serve using each
  obtain ⟨r, hr, hrle⟩ := exists_pos_le_on (Set.finite_Iic L)
    (fun L' => if h : L' ≤ L then rad L' h else 1) (fun L' _ => by
      try dsimp only
      split_ifs with h
      · exact hrad L' h
      · exact one_pos)
  obtain ⟨N, jets, side, θ, Dfix, Nopen, Ngerm, θpos, serveN⟩ := joint through positive L r hr
  obtain ⟨angle, anglePos, angleLe⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) θ (fun j _ => θpos j)
  obtain ⟨V, Vopen, Vgerm, coeffsV⟩ := coeffs positive L
  obtain ⟨Er, Jr, U, Uopen, Ugerm, repsL⟩ := reps positive L
  refine ⟨max jets Jr, Er, N ∩ V ∩ U, Dfix + 2 * max Lc 0, (Nopen.inter Vopen).inter Uopen, ⟨⟨Ngerm, Vgerm⟩, Ugerm⟩,
    fun words keeps inside jet taylor => ⟨side, fun bound =>
    ⟨θ, angle, θpos, anglePos, fun c _ marked grown _asked within demands hside hret hnon gaps => ?_⟩⟩⟩
  have hL : wordBound c.request' ≤ L := c.wordBound_le_asked inside
  have jets' : jets ≤ c.request'.jetOrder := by rw [c.before.jetOrder]; exact (le_max_left _ _).trans jet
  have taylors' : jets ≤ c.request'.taylorOrder := by rw [c.before.taylorOrder]; exact (le_max_left _ _).trans taylor
  have jetsR : Jr ≤ c.request'.jetOrder := by rw [c.before.jetOrder]; exact (le_max_right _ _).trans jet
  have taylorsR : Jr ≤ c.request'.taylorOrder := by rw [c.before.taylorOrder]; exact (le_max_right _ _).trans taylor
  have cert := serveN Lc (N ∩ V ∩ U) words c (inter_subset_left.trans inter_subset_left) marked within hL jets' taylors'
    hside hret (fun j hj => (hnon j hj).trans (angleLe j (Set.mem_univ _)))
  obtain ⟨far, common, ready⟩ := c.atTargets
  obtain ⟨far', common', _, cover⟩ := exists_response_cover c.O common ready
  have repsC : BandRepReads c Dc far' := repsL _ words c far' hL demands
    (jetsR.trans c.working.2.2.2.2.2.2.2.2.1) (taylorsR.trans c.working.2.2.2.2.2.2.2.2.2.1)
    (subset_closure.trans (c.closed.trans inter_subset_right)) common' cover
  have growthWith : BandGrowthWith c Dc far' G := GrowthFixedByWords.growthWith hGrowth c far' hL grown
  have hrL : r ≤ rad (wordBound c.request') hL := by
    have h := hrle (wordBound c.request') (Set.mem_Iic.mpr hL)
    try dsimp only at h
    rwa [dif_pos hL] at h
  have ball : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
      {((wordBound c.request' : ℝ) + 1) * G, a + ((wordBound c.request' : ℝ) + 1) * G,
        ((wordBound c.request' : ℝ) + 1) * G + 1} ∪ FreeLeaves Dc (wordBound c.request') a,
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc :=
    fun x hx R₀ nj box => serve (wordBound c.request') hL x hx R₀ nj
      (box.trans (Metric.closedBall_subset_closedBall hrL))
  have bounds := c.insideBoundSequences_of_fixedPremisesUsing (mode := mode) Dc branches common' cover gaps
    repsC hG growthWith cert (fun x hx => ball x (Or.inl
      (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hx)))
  have free := c.insideFreeSequences_of_fixedPremisesUsing (mode := mode) Dc branches common' cover gaps
    repsC hG growthWith cert ha (fun x hx => ball x (by
      rcases hx with h | h
      · exact Or.inl (readLeaves_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) h)
      · exact Or.inr h))
  have limits := c.insideLimitSequences_of_fixedPremisesUsing (mode := mode) Dc branches common' cover gaps
    repsC hG growthWith coeffsV hL (inter_subset_left.trans inter_subset_right) cert (fun x hx => ball x (Or.inl
      (readLeaves_mono (Set.singleton_subset_iff.mpr
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) hx)))
  exact ⟨bounds, limits, free⟩

theorem insideCoreMark_of_joint_finite (hm : 0 < m) {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (chain : C.tree.array.IsPositive → DerivativeChain C hm)
    (capped : ∀ positive (L : ℕ) (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ L →
      ∀ ν : Retest.FlagExponent m, ∃ Lc : ℝ, CappedTerminalAtDistance ((chain positive).data w) ν Lc)
    (freeZero : ∀ positive, FreeZeroSubtrees (chain positive))
    (growth : ∀ positive, GrowthFixedByWords D continuation (chain positive))
    (reps : ∀ positive, RepsFixedByWords D continuation (chain positive))
    (joint : CertifiedThrough D mark → ∀ positive, JointThrough D continuation (chain positive) mark)
    (coeffs : ∀ positive (L : ℕ), ∃ V : Set (ComplexSpace n), IsOpen V ∧ complexify b ∈ V ∧
      ZeroCoefficientJetsOn (chain positive) L V) :
    InsideCoreMark D continuation mark :=
  insideCoreMark_of_joint_finiteUsing (mode := .slow) hm chain capped freeZero growth reps joint coeffs

/-- A uniform distance across all leaves also supplies the finite-leaf construction. -/
theorem insideCoreMark_of_joint (hm : 0 < m) {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (chain : C.tree.array.IsPositive → DerivativeChain C hm)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWords (chain positive) L Lc)
    (freeZero : ∀ positive, FreeZeroSubtrees (chain positive))
    (growth : ∀ positive, GrowthFixedByWords D continuation (chain positive))
    (reps : ∀ positive, RepsFixedByWords D continuation (chain positive))
    (joint : CertifiedThrough D mark → ∀ positive, JointThrough D continuation (chain positive) mark)
    (coeffs : ∀ positive (L : ℕ), ∃ V : Set (ComplexSpace n), IsOpen V ∧ complexify b ∈ V ∧
      ZeroCoefficientJetsOn (chain positive) L V) :
    InsideCoreMark D continuation mark :=
  insideCoreMark_of_joint_finite hm chain
    (fun positive L w hw ν => by
      obtain ⟨Lc, serve⟩ := capped positive L
      exact ⟨Lc, serve w hw ν⟩)
    freeZero growth reps joint coeffs

theorem insideCoreMark_of_jointUsing {mode : TerminalStripMode} (hm : 0 < m) {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (chain : C.tree.array.IsPositive → DerivativeChain C hm)
    (capped : ∀ positive (L : ℕ), ∃ Lc : ℝ, CappedTerminalWordsUsing mode (chain positive) L Lc)
    (freeZero : ∀ positive, FreeZeroSubtrees (chain positive))
    (growth : ∀ positive, GrowthFixedByWords D continuation (chain positive))
    (reps : ∀ positive, RepsFixedByWords D continuation (chain positive))
    (joint : mode.through D mark → ∀ positive, JointThroughUsing mode D continuation (chain positive) mark)
    (coeffs : ∀ positive (L : ℕ), ∃ V : Set (ComplexSpace n), IsOpen V ∧ complexify b ∈ V ∧
      ZeroCoefficientJetsOn (chain positive) L V) :
    InsideCoreMarkUsing mode D continuation mark :=
  insideCoreMark_of_joint_finiteUsing (mode := mode) hm chain
    (fun positive L w hw ν => by
      obtain ⟨Lc, serve⟩ := capped positive L
      exact ⟨Lc, serve w hw ν⟩)
    freeZero growth reps joint coeffs

#print axioms insideCoreMark_of_jointUsing
#print axioms JointThrough
#print axioms RepsFixedByWords
#print axioms readLeaves_mono
#print axioms CoreConfiguration.wordBound_le_asked
#print axioms insideCoreMark_of_joint_finite
#print axioms insideCoreMark_of_joint

end Hilbert16.CleanRoom
