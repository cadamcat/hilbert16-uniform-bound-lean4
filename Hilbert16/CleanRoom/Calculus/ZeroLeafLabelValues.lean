import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroLeafFamily
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabel
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordsChain
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.PrefixSupport
/-! # The values of the packet at the read labels from the label leaves

The premise of the induction along the sequences of one family (`ChainDecayAlongFamily`) asks, beside the
representatives and the growth of the symbol jets, the decay of the raw values at the read first-negative labels of the
packets of all words up to the bound. For the empty word the packet is the packet itself, and there the values follow
from the leaf of the family at each such label (`LabelValueDecayInnerPastPower`, from a leaf chain at an exponent
through the label, `ZeroLeafLabel`): along a sequence past the levels `q`, the points are past the level of the leaf
eventually, and the evaluation jet at a point of the domain of the label is the germ jet at the lift and input. So the
premise reduces to the representatives, the values of the packets of the nonempty words and the growth
(`ChainOtherPartsAlongFamily`, named premise) and the label leaves at the finitely many read labels.
A first-negative label `α` at the level `p + 1` is the earlier child `α p` of the prefix at band `p` of a first-negative
exponent (`exists_exponent_of_firstNegative_label`), which is where `ZeroLeafLabel` applies.
Source: `04-calculus.tex:494–537`, the induction on the derivative order `04-calculus.tex:513–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open scoped Topology

section Levels

variable {m k : ℕ} {F : FlagSignature m k}

/-- Every comparison of the full levels at `x` is a rate or gap expression at the level `x`. -/
theorem fullLevels_shape (x : ℝ) :
    ∀ e ∈ (fullLevels (m := m) x).comparisons, RateGapExpression e.1 ∧ e.2 = x := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact ⟨rateGap_of_mem_allRateGapExpressions hd, rfl⟩

/-- The full levels are ready at every lower level where they are ready. -/
theorem fullLevels_ready_mono {x y : ℝ} (hyx : y ≤ x) {P : FreePath F} {u : ℝ}
    (h : (fullLevels (m := m) x).Ready P u) : (fullLevels (m := m) y).Ready P u := by
  obtain ⟨h1, h2, h3, h4⟩ := fullLevels_ready h
  exact ready_of_levels (fun e he => (fullLevels_shape y e he).1) (fun e he => (fullLevels_shape y e he).2.le)
    (fun j => hyx.trans (h1 j)) (fun j => hyx.trans (h2 j)) (fun i j hij => hyx.trans (h3 i j hij))
    (fun i j hij => hyx.trans (h4 i j hij))

end Levels

/-- **A first-negative label is an earlier child of a first-negative exponent.** For a first-negative label `α` at the
level `p + 1` there is an exponent whose coordinates are first-negative, have the prefix of `α` before `p`, and exceed
`α p` at `p`: the label's coordinates before `p`, then `α p / 2` when `α p < 0` and `α p + 1` otherwise, then zeros. -/
theorem exists_exponent_of_firstNegative_label {m : ℕ} {p : Fin m} {α : Space (p.val + 1)}
    (hα : Hilbert16.CleanRoom.FirstNegative α) :
    ∃ ν : Retest.FlagExponent m,
      (∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0) ∧
      prefixCoefficients (exponentCoordinates m ν) p = Fin.init α ∧
      α (Fin.last p.val) < exponentCoordinates m ν p := by
  classical
  obtain ⟨r, hr0, hrneg⟩ := hα
  set a : ℝ := α (Fin.last p.val) with ha
  set xp : ℝ := if a < 0 then a / 2 else a + 1 with hxp
  have hxa : a < xp := by
    rw [hxp]
    split_ifs with h
    · linarith
    · linarith
  let x : Space m := fun i =>
    if h : i.val < p.val then α ⟨i.val, Nat.lt_succ_of_lt h⟩ else if i = p then xp else 0
  have hxlt : ∀ (i : Fin m) (h : i.val < p.val), x i = α ⟨i.val, Nat.lt_succ_of_lt h⟩ := fun i h => by
    simp only [x, dif_pos h]
  have hxp' : x p = xp := by
    simp [x]
  refine ⟨exponentOfCoordinates m x, ?_, ?_, ?_⟩
  · rw [exponentCoordinates_ofCoordinates]
    by_cases hrl : r.val < p.val
    · refine ⟨⟨r.val, by omega⟩, fun i hi => ?_, ?_⟩
      · have hi' : i.val < r.val := hi
        rw [hxlt i (by omega)]
        exact hr0 ⟨i.val, by omega⟩ hi'
      · rw [hxlt ⟨r.val, by omega⟩ hrl]
        exact hrneg
    · have hrv : r.val = p.val := by omega
      have hrlast : r = Fin.last p.val := Fin.ext hrv
      have haneg : a < 0 := by
        rw [ha, ← hrlast]
        exact hrneg
      refine ⟨p, fun i hi => ?_, ?_⟩
      · have hi' : i.val < p.val := hi
        rw [hxlt i hi']
        have hir : i.val < r.val := by omega
        exact hr0 ⟨i.val, by omega⟩ hir
      · rw [hxp', hxp, if_pos haneg]
        linarith
  · rw [exponentCoordinates_ofCoordinates]
    funext i
    show x ⟨i.val, lt_trans i.isLt p.isLt⟩ = α (Fin.castSucc i)
    rw [hxlt _ i.isLt]
    rfl
  · rw [exponentCoordinates_ofCoordinates, hxp']
    exact hxa

/-- The child of the prefix of a label at its last coordinate is the label. -/
theorem child_init_last {m : ℕ} (p : Fin m) (α : Space (p.val + 1)) :
    PacketLabel.child p (Fin.init α) (α (Fin.last p.val)) = ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, α⟩ := by
  unfold PacketLabel.child
  rw [Fin.snoc_init_self]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

namespace DerivativeChain

/-- The premises of the decay at one exponent other than the values of the packet itself: the representatives, the
values of the packets of the nonempty words at their read first-negative labels, and the growth of the symbol jets. -/
def DecayAlongOtherAt {hm : 0 < m} (Dc : Hilbert16.CleanRoom.DerivativeChain C hm) (L : ℕ) (A G : ℝ) (sign : Bool)
    (e : Fin (m + 1)) (t : ℕ → Tag) (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ) : Prop :=
  (∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ Hilbert16.CleanRoom.FirstNegative α) → Dc.ReadLabel L α →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
    ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q))) ∧
  (∀ w (α : Space e.val), w ≠ [] → w.length ≤ L →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → Hilbert16.CleanRoom.FirstNegative α →
    Dc.ReadLabel L α →
    Hilbert16.CleanRoom.DecayAt A (fun q => Hilbert16.CleanRoom.germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) [])
      Z) ∧
  (∀ w slot (q : Fin m), w.length < L → q ∈ Hilbert16.CleanRoom.mixedBands hm e → ∀ α : Space e.val,
    (α = 0 ∨ Hilbert16.CleanRoom.FirstNegative α) → Dc.ReadLabel L α →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
    ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
      (prefixFamily (Dc.symbols w slot q) q 0) sign e α,
    ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
      Hilbert16.CleanRoom.ExpGrowthAt G
        (fun i => Hilbert16.CleanRoom.germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z)

/-- The other premises and the values of the packet itself at its read first-negative labels give the premises of the
decay at one exponent. -/
theorem decayAlongAt_of_other {hm : 0 < m} (Dc : Hilbert16.CleanRoom.DerivativeChain C hm) {L : ℕ} {A G : ℝ}
    {sign : Bool} {e : Fin (m + 1)} {t : ℕ → Tag} {x : ℕ → ComplexSpace (n + k)} {Z : ℕ → ℝ}
    (other : DecayAlongOtherAt Dc L A G sign e t x Z)
    (values : ∀ α : Space e.val, reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      Hilbert16.CleanRoom.FirstNegative α → Dc.ReadLabel L α →
      Hilbert16.CleanRoom.DecayAt A (fun q => Hilbert16.CleanRoom.germJet (C.raw sign ⟨e, α⟩) (t q) (x q) []) Z) :
    Dc.DecayAlongAt L A G sign e t x Z := by
  refine ⟨other.1, fun w α hw hr hneg hread => ?_, other.2.2⟩
  rcases w with _ | ⟨slot, w⟩
  · rw [Dc.empty] at hr ⊢
    exact values α hr hneg hread
  · exact other.2.1 _ α (List.cons_ne_nil _ _) hw hr hneg hread

end DerivativeChain

/-- The parts of the premise of the induction along the sequences of one family other than the values of the packet
itself (named premise): along every sequence of members and points of the inner parts at `θ`, `A₁` and `K₁`, past the
levels of the bounds' threshold and at least `D₀` past the cuts, a subsequence on which the derivative chain has the
representatives, the values of the packets of the nonempty words and the growth of the symbol jets, at the lifts and
inputs of the members and the scale of the join cost. -/
def ChainOtherPartsAlongFamily {hm : 0 < m} (Dc : Hilbert16.CleanRoom.DerivativeChain C hm)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (hp : t.band.val + 1 < m) (Aexp G θ A₁ K₁ D₀ : ℝ) : Prop :=
  ∀ (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ (A.test (i q)).admittedRegion (leafThreshold B.threshold q) t.sign t.band .fringe ∧
      (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
      InnerVerticalAt (A.test (i q)) θ A₁ K₁ t.sign t.band (z q)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      DerivativeChain.DecayAlongOtherAt Dc (OwningSymbols.wordBound R) Aexp G t.sign ⟨t.band.val + 1, by omega⟩
        (fun q => (E (i (ψ q))).lift t.sign ⟨t.band.val + 1, hp⟩) (fun q => (A.test (i (ψ q))).input (z (ψ q)))
        (fun q => (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)

/-- **The premise of the induction from the label leaves.** At a transition before the last band, the other parts of
the premise along the sequences of the family, and at every reachable read first-negative label of the band the leaf of
the family at the exponent `A` of the decay, with the admitted fringe in the domains of the raw at the label, give the
premise of the induction along the sequences of the family. -/
theorem chainDecayAlongFamily_of_labels {hm : 0 < m} (Dc : Hilbert16.CleanRoom.DerivativeChain C hm)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (hp : t.band.val + 1 < m) {Aexp G θ A₁ K₁ D₀ : ℝ}
    (other : ChainOtherPartsAlongFamily Dc A E B t hp Aexp G θ A₁ K₁ D₀)
    (labels : ∀ α : Space (t.band.val + 1), reachableRawPrefix C.tree t.sign (Nat.succ_le_of_lt t.band.isLt) α →
      Hilbert16.CleanRoom.FirstNegative α → Dc.ReadLabel (OwningSymbols.wordBound R) α →
      (∀ i, (A.test i).admittedRegion B.threshold t.sign t.band .fringe ⊆
        (E i).domain t.sign ⟨⟨t.band.val + 1, Nat.succ_lt_succ t.band.isLt⟩, α⟩) ∧
      ∃ (K₀ : ℝ) (q₀ : ℕ), LabelValueDecayInnerPastPower A E t.sign t.band
        ⟨⟨t.band.val + 1, Nat.succ_lt_succ t.band.isLt⟩, α⟩ θ A₁ K₁ Aexp K₀ (leafThreshold B.threshold q₀) D₀) :
    ChainDecayAlongFamily Dc A E B t hp Aexp G θ A₁ K₁ D₀ := by
  intro i z hz
  obtain ⟨ψ, hψ, hother⟩ := other i z hz
  refine ⟨ψ, hψ, DerivativeChain.decayAlongAt_of_other Dc hother ?_⟩
  intro α hr hneg hread
  obtain ⟨covers, K₀, q₀, leaf⟩ := labels α hr hneg hread
  refine ⟨K₀, ?_⟩
  filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop q₀] with q hq
  have hzq := hz (ψ q)
  have hreg : z (ψ q) ∈ (A.test (i (ψ q))).admittedRegion (leafThreshold B.threshold q₀) t.sign t.band .fringe :=
    ⟨hzq.1.1, hzq.1.2.1, leafThreshold_ready_mono hq hzq.1.2.2⟩
  have hzB : z (ψ q) ∈ (A.test (i (ψ q))).admittedRegion B.threshold t.sign t.band .fringe :=
    ⟨hzq.1.1, hzq.1.2.1, fun e he => hzq.1.2.2 e (List.mem_append_left _ he)⟩
  have hdom := covers (i (ψ q)) hzB
  have h := leaf (i (ψ q)) (z (ψ q)) hreg hzq.2.1 hzq.2.2
  rw [Hilbert16.CleanRoom.evaluation_jet_eq_germJet _ hdom []] at h
  have hlift : ((E (i (ψ q))).raw t.sign ⟨⟨t.band.val + 1, Nat.succ_lt_succ t.band.isLt⟩, α⟩).lift =
      (E (i (ψ q))).lift t.sign ⟨t.band.val + 1, hp⟩ :=
    (E (i (ψ q))).raw_lift t.sign ⟨t.band.val + 1, hp⟩ α
  rw [hlift] at h
  exact h

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.fullLevels_shape
#print axioms Hilbert16.CleanRoom.Cleanup.fullLevels_ready_mono
#print axioms Hilbert16.CleanRoom.Cleanup.leafThreshold_ready_mono
#print axioms Hilbert16.CleanRoom.Cleanup.exists_exponent_of_firstNegative_label
#print axioms Hilbert16.CleanRoom.Cleanup.child_init_last
#print axioms Hilbert16.CleanRoom.Cleanup.DerivativeChain.DecayAlongOtherAt
#print axioms Hilbert16.CleanRoom.Cleanup.DerivativeChain.decayAlongAt_of_other
#print axioms Hilbert16.CleanRoom.Cleanup.ChainOtherPartsAlongFamily
#print axioms Hilbert16.CleanRoom.Cleanup.chainDecayAlongFamily_of_labels
