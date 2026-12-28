import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveJointSource
import Hilbert16.CleanRoom.Calculus.PositiveLeafTerminal
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The joint source of the bounds at leaves fixed by the words

The read leaves of the words up to a length, with the zero leaves and the prefixed leaves of finitely many exponents, are
finitely many. In a chain of positive packets whose data have capped terminal families at one distance (named premise
`CappedTerminalWords`), one small closed ball about the germ serves all of them: the terminal families along certified
families exist at every read leaf
for every joinless request whose larger box lies in the ball (`terminalAlongCertifiedAt_of_firstNegative` at each leaf,
the least radius). With the joint transport into that ball, the joint source of the bounds at one exponent follows, and
with the representatives, the growth at the exponent `G` fixed by the words and the gaps, the bounds inside the contours.
Source: `03-separation.tex:91–112,149–156,1094–1166,1211–1427`; `04-calculus.tex:494–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The read leaves of finitely many special leaves and exponents are finitely many. -/
theorem finite_readLeaves (Dc : DerivativeChain C hm) (L : ℕ) {special : Set (Space m × ℝ)} {As : Set ℝ}
    (hs : special.Finite) (hA : As.Finite) : (ReadLeaves Dc L special As).Finite := by
  have key : ∀ w : List (ComplexDerivativeSlot (n + k)), {y : Space m × ℝ | y ∈ special ∨
      ∃ (sign : Bool) (b' r : Fin m) (α : Space b'.val) (a : ℝ), a ∈ As ∧
        reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧ FirstNegative α ∧
        Dc.ReadLabel L α ∧ y = readLeaf hm b' α r a}.Finite := by
    intro w
    refine hs.union ?_
    have sub : {y : Space m × ℝ | ∃ (sign : Bool) (b' r : Fin m) (α : Space b'.val) (a : ℝ), a ∈ As ∧
        reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧ FirstNegative α ∧
        Dc.ReadLabel L α ∧ y = readLeaf hm b' α r a} ⊆
        ⋃ (sign : Bool) (b' : Fin m) (r : Fin m), ⋃ a ∈ As, (fun α => readLeaf hm b' α r a) ''
          {α : Space b'.val | reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧
            Dc.ReadLabel L α} := by
      rintro y ⟨sign, b', r, α, a, ha, hr, -, hn, rfl⟩
      simp only [Set.mem_iUnion]
      exact ⟨sign, b', r, a, ha, α, ⟨hr, hn⟩, rfl⟩
    refine Set.Finite.subset ?_ sub
    exact Set.finite_iUnion fun sign => Set.finite_iUnion fun b' => Set.finite_iUnion fun r =>
      hA.biUnion fun a _ => (Dc.finite_readLabel_reachable L (Dc.packet w).tree sign
        (Nat.lt_succ_iff.mp b'.castSucc.isLt)).image _
  have hW := List.finite_length_le (ComplexDerivativeSlot (n + k)) L
  refine (hW.biUnion fun w _ => (key w).image (fun y => (w, y))).subset ?_
  rintro ⟨w, y⟩ ⟨hw, hy⟩
  exact Set.mem_biUnion hw ⟨y, hy, rfl⟩

/-- Capped terminal families at one distance `Lc` for the data of the words up to the length `L`, at every leaf (named
premise; its payers: the leaf chains with their shifts at most a number and the terminal families at a fixed distance
at their last nodes, the numbers fixed with the finitely many words). -/
def CappedTerminalWords (Dc : DerivativeChain C hm) (L : ℕ) (Lc : ℝ) : Prop :=
  ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L → ∀ ν : Retest.FlagExponent m,
    CappedTerminalAtDistance (Dc.data w) ν Lc

def CappedTerminalWordsUsing (mode : TerminalStripMode) (Dc : DerivativeChain C hm) (L : ℕ) (Lc : ℝ) : Prop :=
  ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L → ∀ ν : Retest.FlagExponent m,
    CappedTerminalAtDistanceUsing mode (Dc.data w) ν Lc

/-- One small closed ball about the germ serves the terminal families along certified families at the distance `Lc`
at all the read leaves of the zero leaves and finitely many exponents, using capped terminal families at precisely those read leaves. -/
theorem exists_readLeaves_ball_atUsing {mode : TerminalStripMode} (Dc : DerivativeChain C hm) (L : ℕ)
    {As : Set ℝ} (hA : As.Finite)
    (capped : ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As,
      CappedTerminalAtDistanceUsing mode (Dc.data x.1) (exponentOfCoordinates m x.2.1) Lc) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As, ∀ R₀ : PacketRequest m n k b,
      R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc := by
  classical
  set S := ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As with hS
  have hspecial : ∀ y ∈ ({((0 : Space m), (0 : ℝ))} : Set (Space m × ℝ)),
      y.1 (lastBand hm) = y.2 ∧ (y.1 = 0 ∨ FirstNegative y.1) := by
    rintro y rfl
    exact ⟨rfl, Or.inl rfl⟩
  have each : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc := by
    intro x hx
    obtain ⟨hlast, hell⟩ := readLeaves_good hspecial hx
    obtain ⟨r, hr, serve⟩ := terminalAlongCertifiedAt_of_firstNegativeUsing (mode := mode) (Dc.data x.1) (Dc.positive x.1) hell
      (capped x hx)
    refine ⟨r, hr, fun R₀ nj box => ?_⟩
    have h := serve R₀ nj box
    have e : x.2.1 (packetLastBand (Dc.packet x.1)) = x.2.2 := hlast
    rw [e] at h
    exact h
  choose rad hrad serveRad using each
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_on (finite_readLeaves Dc L (Set.finite_singleton _) hA)
    (fun x => if hx : x ∈ S then rad x hx else 1) (fun x _ => by
      try dsimp only
      split_ifs with hx
      · exact hrad x hx
      · exact one_pos)
  refine ⟨δ, hδ, fun x hx R₀ nj box => serveRad x hx R₀ nj (box.trans
    (Metric.closedBall_subset_closedBall ?_))⟩
  have h := hδle x hx
  try dsimp only at h
  rwa [dif_pos hx] at h

theorem exists_readLeaves_ball_at (Dc : DerivativeChain C hm) (L : ℕ)
    {As : Set ℝ} (hA : As.Finite)
    (capped : ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As,
      CappedTerminalAtDistance (Dc.data x.1) (exponentOfCoordinates m x.2.1) Lc) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As, ∀ R₀ : PacketRequest m n k b,
      R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc :=
  exists_readLeaves_ball_atUsing (mode := .slow) Dc L hA capped

/-- A bound for all leaves in the word family supplies the same ball for the read leaves. -/
theorem exists_readLeaves_ball (Dc : DerivativeChain C hm) (L : ℕ) (capped : CappedTerminalWords Dc L Lc)
    {As : Set ℝ} (hA : As.Finite) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As, ∀ R₀ : PacketRequest m n k b,
      R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc :=
  exists_readLeaves_ball_at Dc L hA (fun x hx => capped x.1 hx.1 _)

/-- The joint source of the bounds at one exponent of the prefixed leaves, from the joint transport into a box and the
terminal families along certified families at the read leaves of the zero leaves and that exponent, for requests with
their boxes in the box. -/
theorem CoreConfiguration.jointBoundSourceAt_of_premisesUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlongUsing mode c Dc (wordBound c.request') box Lf Lc) {A : ℝ}
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))} {A},
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    JointBoundSourceAt c Dc far A Lf := by
  intro sign j i z inside ready lead word hmem _
  have hw : (word, (0 : Space m), (0 : ℝ)).1.length ≤ wordBound c.request' := length_le_wordBound hmem
  obtain ⟨ψ, hψ, h⟩ := c.jointSource_generalUsing (mode := mode) Dc cert (fun x hx => hx.1) hterm sign j i z inside ready lead
    (word, 0, 0) id A A (bandLeaves_subset_readLeaves hw (Set.mem_singleton _) (Set.mem_singleton A))
    (fun _ _ => bandLeaves_subset_readLeaves hw (Set.mem_singleton _) (Set.mem_singleton A))
  refine ⟨ψ, hψ, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨bnd, hb, fr, h1, h2⟩
  · exact Or.inl ⟨h1.zero, h2⟩
  · exact Or.inr ⟨bnd, hb, fr, h1.zero, h2⟩

theorem CoreConfiguration.jointBoundSourceAt_of_premises (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlong c Dc (wordBound c.request') box Lf Lc) {A : ℝ}
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))} {A},
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    JointBoundSourceAt c Dc far A Lf :=
  c.jointBoundSourceAt_of_premisesUsing (mode := .slow) Dc cert hterm

/-- The bounds inside the contours along sequences from the joint transport into a box, the terminal families at the
read leaves for requests with their boxes in the box, the representatives, the growth at an exponent `G`, and the gaps
of the response. -/
theorem CoreConfiguration.insideBoundSequences_of_fixedPremisesUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlongUsing mode c Dc (wordBound c.request') box Lf Lc)
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
        {((wordBound c.request' : ℝ) + 1) * G},
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    InsideBoundSequences c.request' c.O Lf :=
  c.insideBoundSequences_of_joint_with Dc branches common cover gaps reps hG growth
    (c.jointBoundSourceAt_of_premisesUsing (mode := mode) Dc cert hterm)

theorem CoreConfiguration.insideBoundSequences_of_fixedPremises (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlong c Dc (wordBound c.request') box Lf Lc)
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
        {((wordBound c.request' : ℝ) + 1) * G},
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    InsideBoundSequences c.request' c.O Lf :=
  c.insideBoundSequences_of_fixedPremisesUsing (mode := .slow) Dc branches common cover gaps reps hG growth cert hterm

#print axioms finite_readLeaves
#print axioms CappedTerminalWords
#print axioms exists_readLeaves_ball
#print axioms CoreConfiguration.jointBoundSourceAt_of_premisesUsing
#print axioms CoreConfiguration.jointBoundSourceAt_of_premises
#print axioms CoreConfiguration.insideBoundSequences_of_fixedPremisesUsing
#print axioms CoreConfiguration.insideBoundSequences_of_fixedPremises

end Hilbert16.CleanRoom
