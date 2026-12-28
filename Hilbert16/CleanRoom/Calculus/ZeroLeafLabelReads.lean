import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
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
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabel
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafPower
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordsChain
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The leaf at all words from the reads on the leaf chains at first-negative exponents

The label leaf at each reachable read first-negative label `α` of the band comes from a leaf chain at a first-negative
exponent through `α` (`exists_exponent_of_firstNegative_label`, `labelValueDecayInnerPastPower_of_chain_reads`), once
the room of `R₀` meets the item domains and the fits at that exponent and the chains along it meet the reads and the
numbers of the zero leaf (`ChainRootFitsAt`, `ChainReadsAt`, `ChainNumbersAt`). All of these are statements about
`R₀` and its chains only. With the other parts of the premise of the induction (`ChainOtherPartsAlongFamily`, named
premise) and the domains of the raws at the read labels on the admitted fringe, the leaf of the family at every
requested word follows (`zeroSubtreeChildDecayInnerPastPower_of_label_reads`).
Source: `03-separation.tex:1065–1116,1211–1299,1336–1427`; `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The reads of the value leaf on the leaf chains at the exponent `ν` at a band, as for the zero leaf: the selected
room of every upgrade inside the certified test's with its logarithms, a bound of the selected angles, and the start and
the far threshold passed `Lc` past the certified anchors and far out. -/
def ChainReadsAt (D : PacketData C) (R₀ : PacketRequest m n k b) (ν : Retest.FlagExponent m) (sign : Bool) (p : Fin m)
    (Lc : ℝ) : Prop :=
  ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D ν S) (c : ℝ)
    (U : UniformChildUpgrade (chain.node p) c),
    (∀ q, ((U.upgrade q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain ∧
      ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
        ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
          ((S.family.test q).geometry.determination sign p).logarithm l w) ∧
    (∃ e : ℝ, ∀ q, (U.upgrade q).selected.geometry.epsilon p ≤ e) ∧
    ∃ L : ℝ, ∀ q u, (S.family.test q).workingAnchor + Lc ≤ u → L ≤ u →
      (∀ l, L ≤ (S.family.test q).path.rate l u) → (∀ l, L ≤ (S.family.test q).path.referenceLog l u) →
      (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.referenceLog l u -
        (S.family.test q).path.referenceLog l' u) →
      (∀ l l' : Fin m, l < l' → L ≤ (S.family.test q).path.rate l u - (S.family.test q).path.rate l' u) →
      ((chain.node p).member q).test.geometry.commonStart < u ∧
        (U.upgrade q).far.threshold.Ready ((chain.node p).member q).test.path u

/-- False once an upgrade exists: the record's `selectedBound` can be raised
without changing the selected geometry. The label estimate reads the side weights
of its chosen upgrade through `ChosenLabelChain`. -/
def ChainNumbersAt (D : PacketData C) (R₀ : PacketRequest m n k b) (ν : Retest.FlagExponent m) (p : Fin m)
    (θ A₁ K₁ c₀ : ℝ) : Prop :=
  ∀ (S : ControlledHistoryFamily D R₀) (chain : UniformFirstLeafChain D ν S) (c : ℝ)
    (U : UniformChildUpgrade (chain.node p) c),
    θ ≤ U.epsilon / 2 ∧ max U.selectedBound 1 + 3 ≤ A₁ ∧ c₀ ≤ U.precision ∧
      ∀ q, K₁ ≤ (U.upgrade q).selected.geometry.sidePower

/-- **The label leaf at a first-negative label from the reads at first-negative exponents.** For a packet whose
coefficients vanish below zero, at a reachable first-negative label `α` of the level after the band, whose raw has the
admitted fringe in its domains, the reads, numbers, room and fits of the leaf chains at the first-negative exponents
give one level `q` at which the raw at `α` decays on the inner part with the constant `q + 1`. -/
theorem labelValueDecayInnerPastPower_of_reads (D : PacketData C) (positive : C.tree.array.IsPositive)
    (successors : PacketSuccessorFamilies D) {R₀ : PacketRequest m n k b} (no_joins : R₀.retainedJoins = ∅)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) (H₀ : RateThreshold m)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (D₀ Lc θ A₁ K₁ c₀ : ℝ) (hK₁ : 2 ≤ K₁)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain) →
      (∀ q, 0 ≤ signedHeight sign (z q)) →
      (∀ q, signedHeight sign (z q) ≤ ((A.test (i q)).geometry.room sign p).side (z q).re) →
      (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧
        D.uniform_forward_anchors.certified R₀ S ∧
        (∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m) (side : ℝ),
          WithinControls S.family K H side) ∧
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
        (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          sign p (z (ψ q)))
    (reads : ∀ ν : Retest.FlagExponent m,
      (∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0) →
      ChainRootFitsAt C R₀ ν ∧ ChainReadsAt D R₀ ν sign p Lc ∧ ChainNumbersAt D R₀ ν p θ A₁ K₁ c₀)
    (α : Space (p.val + 1)) (hr : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt) α)
    (hneg : Hilbert16.CleanRoom.FirstNegative α)
    (covers : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩) :
    ∃ q : ℕ, LabelValueDecayInnerPastPower A E sign p ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩
      θ A₁ K₁ c₀ ((q : ℝ) + 1) (leafThreshold H₀ q) D₀ := by
  obtain ⟨ν, hνneg, hpre, hlt⟩ := exists_exponent_of_firstNegative_label hneg
  have earlierZero : ∀ (l : Fin m) (a : ℝ), a < exponentCoordinates m ν l →
      ZeroSubtree C.tree (PacketLabel.child l (prefixCoefficients (exponentCoordinates m ν) l) a) :=
    fun l a ha => earlier_zeroSubtree_of_firstNegative positive hνneg l a ha
  have hr' : reachableRawPrefix C.tree sign (Nat.succ_le_of_lt p.isLt)
      (Fin.snoc (Fin.init α) (α (Fin.last p.val)) : Space (p.val + 1)) := by
    rw [Fin.snoc_init_self]
    exact hr
  have hchild := ((reachableRawPrefix_snoc_iff C.tree sign p (Fin.init α) (α (Fin.last p.val)) _).mp hr').2
  have hmem : α (Fin.last p.val) ∈ C.tree.children true p (Fin.init α) ∪ C.tree.children false p (Fin.init α) := by
    cases sign
    · exact Or.inr hchild
    · exact Or.inl hchild
  have hc : α (Fin.last p.val) ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p) := by
    refine ⟨?_, hlt⟩
    rw [hpre]
    exact hmem
  obtain ⟨⟨rootItems, fits⟩, chainReads, numbers⟩ := reads ν hνneg
  have covers' : ∀ i, (A.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign
        (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) (α (Fin.last p.val))) := by
    rw [hpre, child_init_last]
    exact covers
  have h := labelValueDecayInnerPastPower_of_chain_reads D ν earlierZero successors no_joins rootItems fits A E H₀ sign
    p hp hc covers' D₀ Lc θ A₁ K₁ c₀ hK₁ through (fun S chain U => chainReads S chain _ U)
    (fun S chain U => numbers S chain _ U)
  rw [hpre, child_init_last] at h
  exact h

/-- **The leaf of one family at every requested word from the reads at first-negative exponents.** At a zero-prefix
transition before the last band of a family with differentiated bounds, of a packet whose coefficients vanish below
zero and which is pruned at its zero prefixes: the other parts of the premise of the induction at the exponent `A` and
growth exponent `G ≥ 0`, the domains of the raws at the reachable read first-negative labels on the admitted fringe,
and the reads, numbers (at the rate `A`), room and fits of the leaf chains at the first-negative exponents give, at
every rate `c₀ ≤ A - L G`, one level `q` at which the deleted children decay along every requested word on the inner
part at `θ`, `A₁` and `K₁` past `D₀`, with the constant `q + 1`. -/
theorem zeroSubtreeChildDecayInnerPastPower_of_label_reads {hm : 0 < m}
    (Dc : Hilbert16.CleanRoom.DerivativeChain C hm) (pruned : Hilbert16.CleanRoom.ZeroPrefixPruned C)
    (D : PacketData C) (positive : C.tree.array.IsPositive) (successors : PacketSuccessorFamilies D)
    {R₀ : PacketRequest m n k b} (no_joins : R₀.retainedJoins = ∅)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : t.band.val + 1 < m) (hzero : t.prefixValues = 0)
    {Aexp G c₀ : ℝ} (hG : 0 ≤ G) (hc₀ : c₀ ≤ Aexp - (OwningSymbols.wordBound R : ℝ) * G)
    (D₀ Lc θ A₁ K₁ : ℝ) (hK₁ : 2 ≤ K₁)
    (through : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ ((A.test (i q)).geometry.room t.sign t.band).domain) →
      (∀ q, 0 ≤ signedHeight t.sign (z q)) →
      (∀ q, signedHeight t.sign (z q) ≤ ((A.test (i q)).geometry.room t.sign t.band).side (z q).re) →
      (∀ᶠ q in atTop, (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re) →
      (∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
        ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re) →
      ∃ (ψ : ℕ → ℕ) (S : ControlledHistoryFamily D R₀), StrictMono ψ ∧
        D.uniform_forward_anchors.certified R₀ S ∧
        (∃ (K : Blueprint.ComplexPathLiftControl) (H : RateThreshold m) (side : ℝ),
          WithinControls S.family K H side) ∧
        (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) ∧
        (∀ q, (S.family.test q).workingAnchor + Lc ≤ (z (ψ q)).re) ∧
        ∀ q, CertifiedPointClauses (A.test (i (ψ q))) (E (i (ψ q))).lift (S.family.test q) (S.evaluation q)
          t.sign t.band (z (ψ q)))
    (other : ChainOtherPartsAlongFamily Dc A E B t hp Aexp G θ A₁ K₁ D₀)
    (covers : ∀ α : Space (t.band.val + 1), reachableRawPrefix C.tree t.sign (Nat.succ_le_of_lt t.band.isLt) α →
      Hilbert16.CleanRoom.FirstNegative α → Dc.ReadLabel (OwningSymbols.wordBound R) α →
      ∀ i, (A.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
        (E i).domain t.sign ⟨⟨t.band.val + 1, Nat.succ_lt_succ t.band.isLt⟩, α⟩)
    (reads : ∀ ν : Retest.FlagExponent m,
      (∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0) →
      ChainRootFitsAt C R₀ ν ∧ ChainReadsAt D R₀ ν t.sign t.band Lc ∧ ChainNumbersAt D R₀ ν t.band θ A₁ K₁ Aexp) :
    ∃ q : ℕ, ZeroSubtreeChildDecayInnerPastPower A E t (B.transition t ht).truncation.terms θ A₁ K₁ c₀
      ((q : ℝ) + 1) (leafThreshold B.threshold q) D₀ := by
  refine zeroSubtreeChildDecayInnerPastPower_of_chainDecay Dc pruned A E B ht hp hzero hG hc₀
    (chainDecayAlongFamily_of_labels Dc A E B t hp other fun α hr hneg hread => ⟨covers α hr hneg hread, ?_⟩)
  obtain ⟨q, hq⟩ := labelValueDecayInnerPastPower_of_reads D positive successors no_joins A E B.threshold t.sign t.band
    hp D₀ Lc θ A₁ K₁ Aexp hK₁ through reads α hr hneg (covers α hr hneg hread)
  exact ⟨(q : ℝ) + 1, q, hq⟩

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.ChainRootFitsAt
#print axioms Hilbert16.CleanRoom.Cleanup.ChainReadsAt
#print axioms Hilbert16.CleanRoom.Cleanup.ChainNumbersAt
#print axioms Hilbert16.CleanRoom.Cleanup.labelValueDecayInnerPastPower_of_reads
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildDecayInnerPastPower_of_label_reads
