import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedPrefix
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveLeadSequences
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Separation.SuccessorFamilies
/-! # The joint premises of the placed leaves

Two named premises give the placed leaves of a configuration together. The joint transport (`JointCertifiedAlong`):
along every sequence of members with points of one band on or above the real ray, at a fixed lead from the cuts, far out
at every rate and gap level, one subsequence and, for every word up to a length, a certified family of the datum of
the word, anchored at its working anchors, a fixed width behind the points, with bounded geometry constants, side
weights
and polylogarithmic powers and the clauses of a certified test at the points, all on the same tests
(`SameRoomTests`). The terminal families along certified families (`TerminalAlongCertifiedAt`): for every leaf and
every positive angle per band, a terminal family at the leaf anchored at a tail of the points, with angles at most half
the asked ones at the band of the points and the band before, read through the certified tests (`LeafAt`).
The leaves read at a band are finitely many (`finite_leaves`), so finitely many positive angles have a positive lower
bound and finitely many tails a common one. Source: `03-separation.tex:78–112,1128–1147,1211–1299,1335–1392`;
`04-calculus.tex:34–90,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {Lf Lc : ℝ}

/-- Two tests with the same paths, working anchors, ordinary values, geometry errors and rooms. -/
def SameRoomTests {R R' : PacketRequest m n k b} (T : PacketTest F n b R) (U : PacketTest F n b R') : Prop :=
  T.path = U.path ∧ T.workingAnchor = U.workingAnchor ∧ T.ordinary.value = U.ordinary.value ∧
    T.geometry.error = U.geometry.error ∧ ∀ sign j, T.geometry.room sign j = U.geometry.room sign j

theorem SameRoomTests.symm {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SameRoomTests T U) : SameRoomTests U T :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, fun sign j => (h.2.2.2.2 sign j).symm⟩

theorem SameRoomTests.trans {R R' R'' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    {V : PacketTest F n b R''} (h : SameRoomTests T U) (h' : SameRoomTests U V) : SameRoomTests T V :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    fun sign j => (h.2.2.2.2 sign j).trans (h'.2.2.2.2 sign j)⟩

/-- Tests with the same rooms have the same inputs. -/
theorem SameRoomTests.input_eq {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SameRoomTests T U) (z : ℂ) : T.input z = U.input z := by
  unfold PacketTest.input
  rw [h.1, h.2.2.1]

/-- A leaf read through a certified test is read through every test with the same rooms. -/
theorem LeafAt.transfer {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'} {p : Fin m}
    {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m} {e : EarlierTerminalZero G a}
    {I : TerminalIsolation G a last e} {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} {lift lift' : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : LeafAt I T lift sign j z) (same : SameRoomTests T U) (hl : lift = lift') : LeafAt I U lift' sign j z := by
  obtain ⟨path, liftX, window, ⟨rooms, startX, startN⟩, errN, raw⟩ := h
  obtain ⟨hp, -, ho, -, hr⟩ := same
  refine ⟨?_, liftX.trans hl, window, ⟨fun l hl' => ?_, startX, startN⟩, errN, raw⟩
  · unfold SamePacketPath at path ⊢
    rw [← hp, ← ho]
    exact path
  · rw [← hr sign l]
    exact rooms l hl'

/-- Finitely many positive values on a finite set have a positive lower bound. -/
theorem exists_pos_le_on {X : Type} {s : Set X} (hs : s.Finite) (f : X → ℝ) (hf : ∀ x ∈ s, 0 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, δ ≤ f x := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := Set.exists_min_image s f hs hne
    exact ⟨f x₀, hf x₀ hx₀, fun x hx => hmin x hx⟩

/-- Finitely many natural numbers on a finite set have a common upper bound. -/
theorem exists_ge_on {X : Type} {s : Set X} (hs : s.Finite) (g : X → ℕ) : ∃ N : ℕ, ∀ x ∈ s, g x ≤ N := by
  obtain ⟨N, hN⟩ := (hs.image g).bddAbove
  exact ⟨N, fun x hx => hN ⟨x, hx, rfl⟩⟩

/-- The prefix of the leaf of a prefix is that prefix. -/
theorem prefixLeaf_prefix (h : 0 < m) (j : Fin m) (α : Space j.val) (r : Fin m) (a : ℝ) :
    prefixCoefficients (prefixLeaf h j α r a).1 j = α := by
  funext i'
  have hi : i'.val < j.val := i'.isLt
  unfold prefixLeaf prefixCoefficients
  split_ifs <;> exact dif_pos hi

/-- The shape of the leaf of a prefix of band `j`, a band `r` from `j` on and an exponent `a`. -/
theorem prefixLeaf_shape (h : 0 < m) (j : Fin m) (α : Space j.val) {r : Fin m} (a : ℝ) :
    (r < lastBand h ∧ (∀ i', j ≤ i' → i' < lastBand h → (prefixLeaf h j α r a).1 i' = (Pi.single r a : Space m) i') ∧
        (prefixLeaf h j α r a).2 = 0) ∨
      (r = lastBand h ∧ (∀ i', j ≤ i' → i' < lastBand h → (prefixLeaf h j α r a).1 i' = 0) ∧
        (prefixLeaf h j α r a).2 = a) := by
  have hrp : r ≤ lastBand h := Fin.le_def.mpr (by simp only; omega)
  by_cases hr : r < lastBand h
  · refine Or.inl ⟨hr, fun i' hji _ => ?_, by unfold prefixLeaf; rw [if_pos hr]⟩
    unfold prefixLeaf
    rw [if_pos hr]
    exact dif_neg (not_lt.mpr (Fin.le_def.mp hji))
  · refine Or.inr ⟨le_antisymm hrp (not_lt.mp hr), fun i' hji _ => ?_, by unfold prefixLeaf; rw [if_neg hr]⟩
    unfold prefixLeaf
    rw [if_neg hr]
    exact dif_neg (not_lt.mpr (Fin.le_def.mp hji))

/-- The leaf of a prefix `α` of band `j`, a band `r` and an exponent `a`, with its last coordinate the terminal exponent:
the prefix, then `a` at `r`; the terminal exponent is `a` when `r` is the last band and `0` otherwise. -/
def readLeaf (h : 0 < m) (j : Fin m) (α : Space j.val) (r : Fin m) (a : ℝ) : Space m × ℝ :=
  (fun i => if hi : i.val < j.val then α ⟨i.val, hi⟩ else (Pi.single r a : Space m) i,
    if r < lastBand h then 0 else a)

theorem readLeaf_apply_lt (h : 0 < m) (j : Fin m) (α : Space j.val) (r : Fin m) (a : ℝ) (i : Fin m)
    (hi : i.val < j.val) : (readLeaf h j α r a).1 i = α ⟨i.val, hi⟩ := by
  unfold readLeaf
  dsimp only
  rw [dif_pos hi]

/-- The prefix of the read leaf of a prefix is that prefix. -/
theorem readLeaf_prefix (h : 0 < m) (j : Fin m) (α : Space j.val) (r : Fin m) (a : ℝ) :
    prefixCoefficients (readLeaf h j α r a).1 j = α := by
  funext i'
  exact readLeaf_apply_lt h j α r a _ i'.isLt

/-- The shape of the read leaf of a prefix of band `j`, a band `r` and an exponent `a`. -/
theorem readLeaf_shape (h : 0 < m) (j : Fin m) (α : Space j.val) {r : Fin m} (a : ℝ) :
    (r < lastBand h ∧ (∀ i', j ≤ i' → i' < lastBand h → (readLeaf h j α r a).1 i' = (Pi.single r a : Space m) i') ∧
        (readLeaf h j α r a).2 = 0) ∨
      (r = lastBand h ∧ (∀ i', j ≤ i' → i' < lastBand h → (readLeaf h j α r a).1 i' = 0) ∧
        (readLeaf h j α r a).2 = a) := by
  have hrp : r ≤ lastBand h := Fin.le_def.mpr (by simp only; omega)
  have hval : ∀ i' : Fin m, j ≤ i' → (readLeaf h j α r a).1 i' = (Pi.single r a : Space m) i' := by
    intro i' hji
    unfold readLeaf
    dsimp only
    exact dif_neg (not_lt.mpr (Fin.le_def.mp hji))
  by_cases hr : r < lastBand h
  · refine Or.inl ⟨hr, fun i' hji _ => hval i' hji, ?_⟩
    unfold readLeaf
    dsimp only
    rw [if_pos hr]
  · have hreq : r = lastBand h := le_antisymm hrp (not_lt.mp hr)
    refine Or.inr ⟨hreq, fun i' hji hlt => ?_, ?_⟩
    · rw [hval i' hji, Pi.single_apply, if_neg (ne_of_lt (hreq ▸ hlt))]
    · unfold readLeaf
      dsimp only
      rw [if_neg hr]

/-- The last coordinate of a read leaf is its terminal exponent. -/
theorem readLeaf_last (h : 0 < m) (j : Fin m) (α : Space j.val) (r : Fin m) (a : ℝ) :
    (readLeaf h j α r a).1 (lastBand h) = (readLeaf h j α r a).2 := by
  have hjl : j.val ≤ (lastBand h).val := by
    have := j.isLt
    show j.val ≤ m - 1
    omega
  have hrp : r ≤ lastBand h := Fin.le_def.mpr (by simp only; omega)
  unfold readLeaf
  dsimp only
  rw [dif_neg (not_lt.mpr hjl)]
  by_cases hr : r < lastBand h
  · rw [if_pos hr, Pi.single_apply, if_neg (ne_of_gt hr)]
  · have hreq : r = lastBand h := le_antisymm hrp (not_lt.mp hr)
    rw [if_neg hr, hreq, Pi.single_eq_same]

/-- The read leaf of a prefix whose first nonzero coordinate is negative has its first nonzero coordinate negative. -/
theorem readLeaf_firstNegative (h : 0 < m) (j : Fin m) {α : Space j.val} (r : Fin m) (a : ℝ) (hα : FirstNegative α) :
    FirstNegative (readLeaf h j α r a).1 := by
  obtain ⟨s, hs0, hsneg⟩ := hα
  refine ⟨⟨s.val, lt_trans s.isLt j.isLt⟩, fun i hi => ?_, ?_⟩
  · have hi' : i.val < s.val := hi
    rw [readLeaf_apply_lt h j α r a i (lt_trans hi' s.isLt)]
    exact hs0 ⟨i.val, lt_trans hi' s.isLt⟩ (Fin.mk_lt_mk.mpr hi')
  · rw [readLeaf_apply_lt h j α r a _ s.isLt]
    exact hsneg

variable {C : PacketCore Tag F n b} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b} {hm : 0 < m}

/-- The leaves read at a band `b'`: a special leaf `x₀` and the prefixed leaves, with the exponent `a` at a band `r`, of
the reachable prefixes read of the packets of the words up to a length. -/
def bandLeaves (Dc : DerivativeChain C hm) (L : ℕ) (x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)
    (sign : Bool) (b' r : Fin m) (a : ℝ) : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) :=
  {x | x = x₀ ∨ ∃ (w : List (ComplexDerivativeSlot (n + k))) (α : Space b'.val), w.length ≤ L ∧
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧ FirstNegative α ∧
    Dc.ReadLabel L α ∧ x = (w, (readLeaf hm b' α r a).1, (readLeaf hm b' α r a).2)}

/-- The leaves read at a band are finitely many. -/
theorem finite_bandLeaves (Dc : DerivativeChain C hm) (L : ℕ) (x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)
    (sign : Bool) (b' r : Fin m) (a : ℝ) : (bandLeaves Dc L x₀ sign b' r a).Finite := by
  have h2 : {x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ | ∃ (w : List (ComplexDerivativeSlot (n + k)))
      (α : Space b'.val), w.length ≤ L ∧
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧ FirstNegative α ∧
      Dc.ReadLabel L α ∧ x = (w, (readLeaf hm b' α r a).1, (readLeaf hm b' α r a).2)}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (List.finite_length_le (ComplexDerivativeSlot (n + k)) L)
      fun w _ => (Dc.finite_readLabel_reachable L (Dc.packet w).tree sign
        (Nat.lt_succ_iff.mp b'.castSucc.isLt)).image
          (fun α => (w, (readLeaf hm b' α r a).1, (readLeaf hm b' α r a).2))) ?_
    rintro x ⟨w, α, hw, hr, -, hn, rfl⟩
    exact Set.mem_biUnion (x := w) hw ⟨α, ⟨hr, hn⟩, rfl⟩
  refine ((Set.finite_singleton x₀).union h2).subset ?_
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr hx

/-- The words of the leaves read at a band are no longer than the length, when the word of the special leaf is not. -/
theorem bandLeaves_length {Dc : DerivativeChain C hm} {L : ℕ} {x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ}
    (hx₀ : x₀.1.length ≤ L) {sign : Bool} {b' r : Fin m} {a : ℝ}
    {x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ} (hx : x ∈ bandLeaves Dc L x₀ sign b' r a) :
    x.1.length ≤ L := by
  rcases hx with rfl | ⟨w, α, hw, -, -, -, rfl⟩
  · exact hx₀
  · exact hw

/-- The leaves read with special leaves of the words and prefixed leaves of exponents in a set: the words up to a length
with a special leaf, or with the read leaf of a reachable prefix read whose first nonzero
coordinate is negative, at any band and an exponent of the set. -/
def ReadLeaves (Dc : DerivativeChain C hm) (L : ℕ) (special : Set (Space m × ℝ)) (As : Set ℝ) :
    Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) :=
  {x | x.1.length ≤ L ∧ (x.2 ∈ special ∨ ∃ (sign : Bool) (b' r : Fin m) (α : Space b'.val) (a : ℝ), a ∈ As ∧
    reachableRawPrefix (Dc.packet x.1).tree sign (Nat.lt_succ_iff.mp b'.castSucc.isLt) α ∧ FirstNegative α ∧
    Dc.ReadLabel L α ∧ x.2 = readLeaf hm b' α r a)}

/-- The leaves read at a band lie in the read leaves of a set containing their exponent and special leaf. -/
theorem bandLeaves_subset_readLeaves {Dc : DerivativeChain C hm} {L : ℕ}
    {x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ} {special : Set (Space m × ℝ)} {As : Set ℝ}
    (hx₀ : x₀.1.length ≤ L) (hs : x₀.2 ∈ special) {sign : Bool} {b' r : Fin m} {a : ℝ} (ha : a ∈ As) :
    bandLeaves Dc L x₀ sign b' r a ⊆ ReadLeaves Dc L special As := by
  rintro x (rfl | ⟨w, α, hw, hr, hfn, hn, rfl⟩)
  · exact ⟨hx₀, Or.inl hs⟩
  · exact ⟨hw, Or.inr ⟨sign, b', r, α, a, ha, hr, hfn, hn, rfl⟩⟩

/-- A read leaf has its last coordinate as terminal exponent and is zero or first negative, when the special leaves
are. -/
theorem readLeaves_good {Dc : DerivativeChain C hm} {L : ℕ} {special : Set (Space m × ℝ)} {As : Set ℝ}
    (hspecial : ∀ y ∈ special, y.1 (lastBand hm) = y.2 ∧ (y.1 = 0 ∨ FirstNegative y.1))
    {x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ} (hx : x ∈ ReadLeaves Dc L special As) :
    x.2.1 (lastBand hm) = x.2.2 ∧ (x.2.1 = 0 ∨ FirstNegative x.2.1) := by
  rcases hx.2 with hs | ⟨sign, b', r, α, a, -, -, hfn, -, hx2⟩
  · exact hspecial _ hs
  · rw [hx2]
    exact ⟨readLeaf_last hm b' α r a, Or.inr (readLeaf_firstNegative hm b' r a hfn)⟩

/-- The joint transport of the certified families of the data of the words through the points (named premise; the
interface read from the certified data of all words up to a length together): joinless requests of the words with their
larger boxes in a given set, and bounds of the
geometry constants, side weights and polylogarithmic powers; along every sequence of members of the input family with
points in their rooms of a band on or above the real ray, at leads at least `Lf` from the cuts of the members, far out
at every
rate and gap level, one subsequence and tests, and for every word up to the length a certified family of its datum,
slow on strips, anchored at its working anchors, at least `Lc` behind the points, within the bounds, with the clauses
of a
certified test at the points with the lifts of the seeds, on the same tests. -/
def JointCertifiedAlong (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (L : ℕ)
    (box : Set (ComplexSpace n)) (Lf Lc : ℝ) : Prop :=
  ∃ (Rw : List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b) (K W : ℝ) (N : ℕ),
    (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
      (Rw w).retainedJoins = ∅ ∧ (Rw w).ordinary.larger ⊆ box) ∧
    ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((c.A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((c.A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ q, Lf ≤ familyLead c.A (i q) (z q)) →
      (∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H.Ready (c.A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (R' : PacketRequest m n k b) (S₀ : ℕ → PacketTest F n b R'), StrictMono ψ ∧
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
        ∃ S : Hilbert16.Separation.ControlledHistoryFamily (Dc.data w) (Rw w),
          (Dc.data w).uniform_forward_anchors.certified (Rw w) S ∧ S.SlowStrips ∧
          (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
          (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
          (∀ q, (S.family.test q).geometry.constant ≤ K ∧ (S.family.test q).geometry.sideWeight ≤ W ∧
            (S.family.test q).geometry.polylogPower ≤ N) ∧
          (∀ q, CertifiedPointAt (c.A.test (i (ψ q))) (c.seed (i (ψ q))).lift (S.family.test q) (S.evaluation q)
            sign j (z (ψ q))) ∧
          ∀ q, SameRoomTests (S.family.test q) (S₀ q)

def JointCertifiedAlongUsing (mode : TerminalStripMode) (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (L : ℕ)
    (box : Set (ComplexSpace n)) (Lf Lc : ℝ) : Prop :=
  ∃ (Rw : List (ComplexDerivativeSlot (n + k)) → PacketRequest m n k b) (K W : ℝ) (N : ℕ),
    (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
      (Rw w).retainedJoins = ∅ ∧ (Rw w).ordinary.larger ⊆ box) ∧
    ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((c.A.test (i q)).geometry.room sign j).domain) → (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((c.A.test (i q)).geometry.room sign j).side (z q).re) →
      (∀ q, Lf ≤ familyLead c.A (i q) (z q)) →
      (∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H.Ready (c.A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (R' : PacketRequest m n k b) (S₀ : ℕ → PacketTest F n b R'), StrictMono ψ ∧
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
        ∃ S : Hilbert16.Separation.ControlledHistoryFamily (Dc.data w) (Rw w),
          (Dc.data w).uniform_forward_anchors.certified (Rw w) S ∧ mode.certified S ∧
          mode.anchors S.family ∧
          (∀ q, mode.stripStart (S.family.test q) + Lc ≤ (z (ψ q)).re) ∧
          (∀ q, (S.family.test q).geometry.constant ≤ K ∧ (S.family.test q).geometry.sideWeight ≤ W ∧
            (S.family.test q).geometry.polylogPower ≤ N) ∧
          (∀ q, CertifiedPointAt (c.A.test (i (ψ q))) (c.seed (i (ψ q))).lift (S.family.test q) (S.evaluation q)
            sign j (z (ψ q))) ∧
          ∀ q, SameRoomTests (S.family.test q) (S₀ q)

/-- Terminal families along certified families (named premise): along every certified family of a datum `D'` at a
joinless request `R₀`, anchored at its working anchors, points of one band in the rooms of its tests at least `Lc`
past its working anchors, and positive angles `low` per band, a terminal family at the leaf `ell` with last exponent
`e` and backstep at most `Lc`, anchored at a tail of the points, with angles at most half of `low` at the band of the
points and the band before,
read through the tests of the family at the points with their lifts. -/
def TerminalAlongCertifiedAt {C' : PacketCore Tag F n b} (D' : PacketData C') (R₀ : PacketRequest m n k b)
    (p : Fin m) (last : p.val + 1 = m) (ell : Space m) (e : ℝ) (Lc : ℝ) : Prop :=
  ∀ (S : Hilbert16.Separation.ControlledHistoryFamily D' R₀), D'.uniform_forward_anchors.certified R₀ S →
    (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
    ∀ (sign : Bool) (j : Fin m) (z : ℕ → ℂ) (low : Fin m → ℝ), (∀ l, 0 < low l) →
    (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z q).re) →
    (∀ q, z q ∈ ((S.family.test q).geometry.room sign j).domain) →
    ∃ (N : ℕ) (T : ControlledTerminalFamily D'.pathSupply p ell e last),
      (∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → 2 * T.epsilon l ≤ low l) ∧ T.backstep ≤ Lc ∧
      ∀ q, T.anchor q = (z (q + N)).re ∧
        LeafAt (T.isolated q) (S.family.test (q + N)) (S.evaluation (q + N)).lift sign j (z (q + N))

/-- Along a chosen family, the terminal comparison uses the distance from its working cut.
The bounded-strip case imposes no offset between the tuning anchor and the cut.
Source: `02-flags.tex:288–291`; `03-separation.tex:1144–1160,1335–1392`. -/
def TerminalAlongCertifiedAtUsing (mode : TerminalStripMode) {C' : PacketCore Tag F n b} (D' : PacketData C') (R₀ : PacketRequest m n k b)
    (p : Fin m) (last : p.val + 1 = m) (ell : Space m) (e : ℝ) (Lc : ℝ) : Prop :=
  ∀ (S : Hilbert16.Separation.ControlledHistoryFamily D' R₀), D'.uniform_forward_anchors.certified R₀ S →
    mode.anchors S.family →
    ∀ (sign : Bool) (j : Fin m) (z : ℕ → ℂ) (low : Fin m → ℝ), (∀ l, 0 < low l) →
    (∀ q, mode.stripStart (S.family.test q) + Lc ≤ (z q).re) →
    (∀ q, z q ∈ ((S.family.test q).geometry.room sign j).domain) →
    ∃ (N : ℕ) (T : ControlledTerminalFamily D'.pathSupply p ell e last),
      (∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → 2 * T.epsilon l ≤ low l) ∧ T.backstep ≤ Lc ∧
      ∀ q, T.anchor q = (z (q + N)).re ∧
        LeafAt (T.isolated q) (S.family.test (q + N)) (S.evaluation (q + N)).lift sign j (z (q + N))

#print axioms LeafAt.transfer
#print axioms exists_pos_le_on
#print axioms exists_ge_on
#print axioms prefixLeaf_prefix
#print axioms prefixLeaf_shape
#print axioms finite_bandLeaves
#print axioms readLeaf_prefix
#print axioms readLeaf_shape
#print axioms readLeaf_last
#print axioms readLeaf_firstNegative
#print axioms bandLeaves_subset_readLeaves
#print axioms readLeaves_good

end Hilbert16.CleanRoom
