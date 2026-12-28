import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveCoupledZero
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveFreeFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointFixed
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveJointSource
import Hilbert16.CleanRoom.Calculus.PositiveLeafTerminal
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveReadFree
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PositiveZeroEarlierRooms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.Pending.UniformTerminalFamily
/-! # The joint source of the decay after a free derivative at leaves fixed by the words

The leaf of the earliest free index `l` of a word has one exponent `a > 0` at the node of `l`, below every positive
child of the zero prefix at that node in the packets of the words up to a length (finitely many left-finite child sets,
so `a` is fixed by the words). Then every earlier child of the leaf has a zero subtree in the packet of the word: before
the node and below zero by positivity, the zero child at the node by the free derivative (named premise of the chain,
`04-calculus.tex:588–592`), and every label through `a` or a positive coordinate below it at the node because these are
no children there (`absent_leaf`). So one small closed ball about the germ serves the terminal families along certified
families at the free leaves and at the read leaves together, and with the joint transport into that ball the joint
source of the free decay at one exponent follows.
Source: `03-separation.tex:91–112,1094–1166,1211–1427`; `04-calculus.tex:575–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
  Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {Lf Lc : ℝ}

/-- In a positive packet whose zero child at a node has a zero subtree, the leaf with one exponent `a > 0` at the node,
below every positive child of the zero prefix there, has zero earlier subtrees at every band. -/
theorem earlierZero_of_free (positive : C.tree.array.IsPositive) {node : Fin m}
    (zero : ZeroSubtree C.tree (PacketLabel.child node 0 0)) {a : ℝ} (ha : 0 < a)
    (below : ∀ (sign : Bool) (c : ℝ), c ∈ C.tree.children sign node 0 → 0 < c → a < c)
    (p : Fin m) (c : ℝ) (hc : c < (Pi.single node a : Space m) p) :
    ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (Pi.single node a) p) c) := by
  have hsingle : ∀ i : Fin m, i < node → (Pi.single node a : Space m) i = 0 := fun i hi => by
    simp [ne_of_lt hi]
  rcases lt_or_ge node p with hnp | hpn
  · -- after the node: every label of the subtree passes through `a` at the node, which is no child there
    intro sign ν extension
    have hpre : ∀ i : Fin m, i < p → exponentCoordinates m ν i = (Pi.single node a : Space m) i := by
      intro i hi
      have hi' : i.val < p.val := hi
      have member := extension (⟨i.val, Nat.lt_trans hi' (Nat.lt_succ_self _)⟩ : Fin (p.val + 1))
      change exponentCoordinates m ν i = (Fin.snoc (prefixCoefficients (Pi.single node a) p) c :
        Space (p.val + 1)) ((⟨i.val, hi'⟩ : Fin p.val).castSucc) at member
      rw [Fin.snoc_castSucc] at member
      exact member
    have hnode : exponentCoordinates m ν node = a := by
      rw [hpre node hnp]
      simp
    have hzero : PacketLabel.takePrefix (exponentCoordinates m ν) node = 0 := by
      funext i
      have hi : (⟨i.val, lt_trans i.isLt node.isLt⟩ : Fin m) < node := Fin.lt_def.mpr i.isLt
      exact (hpre _ (hi.trans hnp)).trans (hsingle _ hi)
    have h := C.tree.absent_leaf sign (exponentCoordinates m ν) node (by
      rw [hzero, hnode]
      intro hmem
      exact lt_irrefl a (below sign a hmem ha))
    simpa only [exponentOfCoordinates_coordinates] using h
  · have hpre0 : prefixCoefficients (Pi.single node a : Space m) p = 0 := prefixCoefficients_lastZero hpn hsingle
    rw [hpre0]
    have hzero_pre : prefixCoefficients (0 : Space m) p = 0 := by
      funext i
      rfl
    rcases lt_or_ge c 0 with hneg | hnn
    · have h := earlierZero_of_firstNegative positive (Or.inl rfl) p c (by simpa using hneg)
      rwa [hzero_pre] at h
    · rcases lt_or_eq_of_le hpn with hlt | rfl
      · exfalso
        have h0 : (Pi.single node a : Space m) p = 0 := hsingle p hlt
        linarith
      · have hca : c < a := by simpa using hc
        rcases lt_or_eq_of_le hnn with hpos | rfl
        · -- a positive coordinate below `a` at the node: no child there
          intro sign ν extension
          have hpre : ∀ i : Fin m, i < p → exponentCoordinates m ν i = 0 := by
            intro i hi
            have hi' : i.val < p.val := hi
            have member := extension (⟨i.val, Nat.lt_trans hi' (Nat.lt_succ_self _)⟩ : Fin (p.val + 1))
            change exponentCoordinates m ν i = (Fin.snoc (0 : Space p.val) c : Space (p.val + 1))
              ((⟨i.val, hi'⟩ : Fin p.val).castSucc) at member
            rw [Fin.snoc_castSucc] at member
            exact member
          have hp : exponentCoordinates m ν p = c := by
            have active := extension (Fin.last p.val)
            change exponentCoordinates m ν p = (Fin.snoc (0 : Space p.val) c : Space (p.val + 1)) (Fin.last p.val)
              at active
            rw [Fin.snoc_last] at active
            exact active
          have hzero : PacketLabel.takePrefix (exponentCoordinates m ν) p = 0 := by
            funext i
            exact hpre _ (Fin.lt_def.mpr i.isLt)
          have h := C.tree.absent_leaf sign (exponentCoordinates m ν) p (by
            rw [hzero, hp]
            intro hmem
            exact lt_irrefl a ((below sign c hmem hpos).trans hca))
          simpa only [exponentOfCoordinates_coordinates] using h
        · exact zero

/-- At the leaf with one exponent `a > 0` at a node, below every positive child of the zero prefix there, in a positive
packet whose zero child at the node has a zero subtree and whose datum has the capped terminal families at the
distance `Lc` at the leaf, there is a small closed ball about the germ such that the terminal families along certified
families at that distance exist at the leaf for every joinless request whose larger box lies in the ball. -/
theorem terminalAlongCertifiedAt_of_freeUsing {mode : TerminalStripMode} (D : PacketData C)
    (positive : C.tree.array.IsPositive) {node : Fin m} (zero : ZeroSubtree C.tree (PacketLabel.child node 0 0))
    {a : ℝ} (ha : 0 < a) (below : ∀ (sign : Bool) (c : ℝ), c ∈ C.tree.children sign node 0 → 0 < c → a < c)
    (capped : CappedTerminalAtDistanceUsing mode D (exponentOfCoordinates m (Pi.single node a : Space m)) Lc) :
    ∃ r : ℝ, 0 < r ∧ ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAtUsing mode D R₀ (packetLastBand C) (packetLastBand_last C) (Pi.single node a)
        ((Pi.single node a : Space m) (packetLastBand C)) Lc := by
  have hν : exponentCoordinates m (exponentOfCoordinates m (Pi.single node a : Space m)) = Pi.single node a :=
    exponentCoordinates_ofCoordinates m _
  have ez : ∀ (p : Fin m) (c : ℝ), c < exponentCoordinates m (exponentOfCoordinates m (Pi.single node a : Space m)) p →
      ZeroSubtree C.tree (PacketLabel.child p
        (prefixCoefficients (exponentCoordinates m (exponentOfCoordinates m (Pi.single node a : Space m))) p) c) := by
    rw [hν]
    exact earlierZero_of_free positive zero ha below
  obtain ⟨r, hr, troom, iroom⟩ := exists_zero_earlier_rooms C (exponentOfCoordinates m (Pi.single node a : Space m))
    (fun c hc => ez _ c hc)
  refine ⟨r, hr, fun R₀ nj box => ?_⟩
  have h := terminalAlongCertifiedAt_of_chainUsing (mode := mode) D (exponentOfCoordinates m (Pi.single node a : Space m)) ez capped R₀
    nj _ (isCompact_closedBall _ _) box troom iroom
  rw [hν] at h
  exact h

theorem terminalAlongCertifiedAt_of_free (D : PacketData C)
    (positive : C.tree.array.IsPositive) {node : Fin m} (zero : ZeroSubtree C.tree (PacketLabel.child node 0 0))
    {a : ℝ} (ha : 0 < a) (below : ∀ (sign : Bool) (c : ℝ), c ∈ C.tree.children sign node 0 → 0 < c → a < c)
    (capped : CappedTerminalAtDistance D (exponentOfCoordinates m (Pi.single node a : Space m)) Lc) :
    ∃ r : ℝ, 0 < r ∧ ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAt D R₀ (packetLastBand C) (packetLastBand_last C) (Pi.single node a)
        ((Pi.single node a : Space m) (packetLastBand C)) Lc :=
  terminalAlongCertifiedAt_of_freeUsing (mode := .slow) D positive zero ha below capped

/-- The last coordinate of the vector of the free leaf of exponent `a` is its last exponent. -/
theorem freeLeafAt_last (hm : 0 < m) (node : Fin m) (a : ℝ) :
    (Pi.single node a : Space m) (lastBand hm) = (freeLeafAt hm node a).2 := by
  unfold freeLeafAt
  by_cases hn : node < lastBand hm
  · rw [if_pos hn]
    simp [Pi.single_apply, ne_of_gt hn]
  · rw [if_neg hn]
    have he : node = lastBand hm := le_antisymm (lastBand_ge hm node) (not_lt.mp hn)
    rw [he]
    simp

variable {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- The zero child at the node of the earliest free index of a word has a zero subtree in the packet of the word
(named premise of the chain): the free derivative kills the terms whose first active index is after the node.
Source: `04-calculus.tex:588–592`. -/
def FreeZeroSubtrees (Dc : DerivativeChain C hm) : Prop :=
  ∀ (w : List (ComplexDerivativeSlot (n + k))) (l : Fin k), EarliestFreeDerivative (F := F) w l →
    ZeroSubtree (Dc.packet w).tree (PacketLabel.child (F.freeNode l) 0 0)

/-- One exponent `a > 0` below every positive child of the zero prefix at every node in the packets of the words up to
a length: the child sets are left-finite and the words, sides and nodes are finitely many. -/
theorem exists_free_exponent (Dc : DerivativeChain C hm) (L : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
      ∀ (sign : Bool) (node : Fin m) (c : ℝ), c ∈ (Dc.packet w).tree.children sign node 0 → 0 < c → a < c := by
  classical
  set X : Set ℝ := ⋃ w ∈ {w : List (ComplexDerivativeSlot (n + k)) | w.length ≤ L},
    ⋃ (sign : Bool) (node : Fin m), (Dc.packet w).tree.children sign node 0 ∩ Set.Iic 1 with hX
  have hfin : X.Finite := (List.finite_length_le _ L).biUnion fun w _ =>
    Set.finite_iUnion fun sign => Set.finite_iUnion fun node =>
      (Dc.packet w).tree.children_left_finite sign node 0 1
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_on (hfin.inter_of_left (Set.Ioi 0)) id (fun x hx => hx.2)
  refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) one_half_pos, fun w hw sign node c hc hpos => ?_⟩
  by_cases hc1 : c ≤ 1
  · have hmem : c ∈ X ∩ Set.Ioi 0 := by
      refine ⟨?_, hpos⟩
      rw [hX]
      exact Set.mem_biUnion (x := w) hw (Set.mem_iUnion.mpr ⟨sign, Set.mem_iUnion.mpr ⟨node, ⟨hc, hc1⟩⟩⟩)
    have h := hδle c hmem
    simp only [id] at h
    linarith [min_le_left (δ / 2) (1 / 2)]
  · linarith [min_le_right (δ / 2) (1 / 2)]

/-- The free leaves of exponent `a` of the words up to a length: each word with the leaf of exponent `a` at the node of
an earliest free index. -/
def FreeLeaves (Dc : DerivativeChain C hm) (L : ℕ) (a : ℝ) :
    Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) :=
  {x | x.1.length ≤ L ∧ ∃ l : Fin k, EarliestFreeDerivative (F := F) x.1 l ∧ x.2 = freeLeafAt hm (F.freeNode l) a}

/-- The free leaves are finitely many. -/
theorem finite_freeLeaves (Dc : DerivativeChain C hm) (L : ℕ) (a : ℝ) : (FreeLeaves Dc L a).Finite := by
  refine ((List.finite_length_le (ComplexDerivativeSlot (n + k)) L).biUnion fun w _ =>
    Set.finite_range fun l : Fin k => (w, freeLeafAt hm (F.freeNode l) a)).subset ?_
  rintro ⟨w, y⟩ ⟨hw, l, -, hy⟩
  refine Set.mem_biUnion (x := w) hw ⟨l, ?_⟩
  simp only at hy
  rw [hy]

/-- One small closed ball about the germ serves the terminal families along certified families at the read leaves of
the zero leaves and finitely many exponents and at the free leaves of an exponent `a > 0` below every positive child of
the zero prefixes, in a chain of positive packets whose data have capped terminal families at the distance `Lc` and
whose zero children at the free nodes have zero subtrees. -/
theorem exists_jointLeaves_ball_atUsing {mode : TerminalStripMode} (Dc : DerivativeChain C hm)
    (freeZero : FreeZeroSubtrees Dc) (L : ℕ) {a : ℝ} (ha : 0 < a)
    (below : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
      ∀ (sign : Bool) (node : Fin m) (c : ℝ), c ∈ (Dc.packet w).tree.children sign node 0 → 0 < c → a < c)
    {As : Set ℝ} (hA : As.Finite)
    (capped : ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As ∪ FreeLeaves Dc L a,
      CappedTerminalAtDistanceUsing mode (Dc.data x.1) (exponentOfCoordinates m x.2.1) Lc) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As ∪ FreeLeaves Dc L a,
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc := by
  classical
  set S := ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As ∪ FreeLeaves Dc L a with hS
  obtain ⟨r₁, hr₁, serve₁⟩ := exists_readLeaves_ball_atUsing (mode := mode) Dc L hA (fun x hx => capped x (Or.inl hx))
  have each : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc := by
    rintro x (hx | ⟨hw, l, earliest, hx2⟩)
    · exact ⟨r₁, hr₁, serve₁ x hx⟩
    · have hcap := capped x (Or.inr ⟨hw, l, earliest, hx2⟩)
      rw [hx2] at hcap
      obtain ⟨r, hr, serve⟩ := terminalAlongCertifiedAt_of_freeUsing (mode := mode) (Dc.data x.1) (Dc.positive x.1)
        (freeZero x.1 l earliest) ha (fun sign c hc hpos => below x.1 hw sign _ c hc hpos) hcap
      refine ⟨r, hr, fun R₀ nj box => ?_⟩
      have h := serve R₀ nj box
      have e : (Pi.single (F.freeNode l) a : Space m) (packetLastBand (Dc.packet x.1)) =
          (freeLeafAt hm (F.freeNode l) a).2 := freeLeafAt_last hm _ a
      rw [e] at h
      rw [hx2]
      exact h
  choose rad hrad serveRad using each
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_on ((finite_readLeaves Dc L (Set.finite_singleton _) hA).union
    (finite_freeLeaves Dc L a)) (fun x => if hx : x ∈ S then rad x hx else 1) (fun x _ => by
      try dsimp only
      split_ifs with hx
      · exact hrad x hx
      · exact one_pos)
  refine ⟨δ, hδ, fun x hx R₀ nj box => serveRad x hx R₀ nj (box.trans
    (Metric.closedBall_subset_closedBall ?_))⟩
  have h := hδle x hx
  try dsimp only at h
  rwa [dif_pos hx] at h

theorem exists_jointLeaves_ball_at (Dc : DerivativeChain C hm)
    (freeZero : FreeZeroSubtrees Dc) (L : ℕ) {a : ℝ} (ha : 0 < a)
    (below : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
      ∀ (sign : Bool) (node : Fin m) (c : ℝ), c ∈ (Dc.packet w).tree.children sign node 0 → 0 < c → a < c)
    {As : Set ℝ} (hA : As.Finite)
    (capped : ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As ∪ FreeLeaves Dc L a,
      CappedTerminalAtDistance (Dc.data x.1) (exponentOfCoordinates m x.2.1) Lc) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As ∪ FreeLeaves Dc L a,
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc :=
  exists_jointLeaves_ball_atUsing (mode := .slow) Dc freeZero L ha below hA capped

/-- A bound for all leaves in the word family supplies the same ball for its read and free leaves. -/
theorem exists_jointLeaves_ball (Dc : DerivativeChain C hm)
    (freeZero : FreeZeroSubtrees Dc) (L : ℕ) (capped : CappedTerminalWords Dc L Lc) {a : ℝ} (ha : 0 < a)
    (below : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
      ∀ (sign : Bool) (node : Fin m) (c : ℝ), c ∈ (Dc.packet w).tree.children sign node 0 → 0 < c → a < c)
    {As : Set ℝ} (hA : As.Finite) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ReadLeaves Dc L {((0 : Space m), (0 : ℝ))} As ∪ FreeLeaves Dc L a,
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc :=
  exists_jointLeaves_ball_at Dc freeZero L ha below hA (fun x hx =>
    capped x.1 (hx.elim (fun h => h.1) (fun h => h.1)) _)

/-- The joint source of the decay after a free derivative at one exponent of the prefixed leaves, with the leaf of
exponent `a` at the node of the free index, from the joint transport into a box and the terminal families along
certified families at the read leaves of the zero leaves and that exponent and at the free leaves of `a`, for requests
with their boxes in the box. -/
theorem CoreConfiguration.jointFreeSourceAt_of_premisesUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlongUsing mode c Dc (wordBound c.request') box Lf Lc) {a A : ℝ}
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))} {A} ∪
        FreeLeaves Dc (wordBound c.request') a,
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    JointFreeSourceAt c Dc far a A Lf := by
  intro word hmem l earliest sign j i z inside ready lead
  have hw : word.length ≤ wordBound c.request' := length_le_wordBound hmem
  have hjn : j ≤ F.freeNode l := (inside 0).1
  have hx₀ : (word, freeLeafAt hm (F.freeNode l) a) ∈ FreeLeaves Dc (wordBound c.request') a :=
    ⟨hw, l, earliest, rfl⟩
  have sub : ∀ b' : Fin m, bandLeaves Dc (wordBound c.request') (word, freeLeafAt hm (F.freeNode l) a) sign b' b' A ⊆
      ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))} {A} ∪ FreeLeaves Dc (wordBound c.request') a := by
    intro b'
    rintro x (rfl | ⟨w, α, hw', hr, hfn, hn, rfl⟩)
    · exact Or.inr hx₀
    · exact Or.inl ⟨hw', Or.inr ⟨sign, b', b', α, A, rfl, hr, hfn, hn, rfl⟩⟩
  obtain ⟨ψ, hψ, h⟩ := c.jointSource_generalUsing (mode := mode) Dc cert (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) hterm
    sign j i z (fun q => (inside q).2) ready lead (word, freeLeafAt hm (F.freeNode l) a) id A A (sub j)
    (fun bnd _ => sub bnd)
  refine ⟨ψ, hψ, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨bnd, hb, fr, h1, h2⟩
  · exact Or.inl ⟨h1.freeAt hjn, h2⟩
  · have hbn : bnd ≤ F.freeNode l := (Fin.le_def.mpr (by omega)).trans hjn
    exact Or.inr ⟨bnd, hb, fr, h1.freeAt hbn, h2⟩

theorem CoreConfiguration.jointFreeSourceAt_of_premises (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m} {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlong c Dc (wordBound c.request') box Lf Lc) {a A : ℝ}
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))} {A} ∪
        FreeLeaves Dc (wordBound c.request') a,
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    JointFreeSourceAt c Dc far a A Lf :=
  c.jointFreeSourceAt_of_premisesUsing (mode := .slow) Dc cert hterm

/-- The decay after a free derivative inside the contours along sequences from the joint transport into a box, the
terminal families at the read leaves and the free leaves for requests with their boxes in the box, the representatives,
the growth at an exponent `G`, and the gaps of the response. -/
theorem CoreConfiguration.insideFreeSequences_of_fixedPremisesUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlongUsing mode c Dc (wordBound c.request') box Lf Lc) {a : ℝ} (ha : 0 < a)
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
        {a + ((wordBound c.request' : ℝ) + 1) * G} ∪ FreeLeaves Dc (wordBound c.request') a,
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    InsideFreeSequences c.request' c.O Lf :=
  c.insideFreeSequences_of_joint_with Dc branches common cover gaps reps hG growth
    (c.jointFreeSourceAt_of_premisesUsing (mode := mode) Dc cert hterm) ha

theorem CoreConfiguration.insideFreeSequences_of_fixedPremises (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixPruned C) {far : RateThreshold m} (common : CommonFar c.A far)
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (gaps : ZeroPrefixGaps c.request' c.O) (reps : BandRepReads c Dc far) {G : ℝ} (hG : 0 ≤ G)
    (growth : BandGrowthWith c Dc far G) {box : Set (ComplexSpace n)}
    (cert : JointCertifiedAlong c Dc (wordBound c.request') box Lf Lc) {a : ℝ} (ha : 0 < a)
    (hterm : ∀ x ∈ ReadLeaves Dc (wordBound c.request') {((0 : Space m), (0 : ℝ))}
        {a + ((wordBound c.request' : ℝ) + 1) * G} ∪ FreeLeaves Dc (wordBound c.request') a,
      ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc) :
    InsideFreeSequences c.request' c.O Lf :=
  c.insideFreeSequences_of_fixedPremisesUsing (mode := .slow) Dc branches common cover gaps reps hG growth cert ha hterm

#print axioms earlierZero_of_free
#print axioms terminalAlongCertifiedAt_of_freeUsing
#print axioms terminalAlongCertifiedAt_of_free
#print axioms freeLeafAt_last
#print axioms exists_free_exponent
#print axioms finite_freeLeaves
#print axioms exists_jointLeaves_ball
#print axioms CoreConfiguration.jointFreeSourceAt_of_premisesUsing
#print axioms CoreConfiguration.jointFreeSourceAt_of_premises
#print axioms CoreConfiguration.insideFreeSequences_of_fixedPremisesUsing
#print axioms CoreConfiguration.insideFreeSequences_of_fixedPremises

end Hilbert16.CleanRoom
