import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CleanedLastBand
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ZeroLeafPower
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordsAt
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The deleted children of one family along every requested word, from the derivative chain

The family form of the leaf at every requested word (`ZeroSubtreeChildDecayInnerPastPower`) from the induction on words
at one exponent along sequences (`DerivativeChain.decayAt_negative`). Along a sequence of members and points of a family
at a zero-prefix transition before the last band, when a derivative chain of the packet has the premises of the decay at
one exponent `A` with the growth exponent `G ≥ 0` of its symbol jets (`DerivativeChain.DecayAlongAt`) at the lifts and
inputs of the members and the scale of the join cost, the jets of each deleted child along each requested word decay at
`A - |u| G`, so at every rate `c₀ ≤ A - L G`, `L` the bound of the lengths of the words: the label of a deleted child is
reachable (the tree is pruned at its zero prefixes), first-negative and within every cap, and the jet of the evaluation
is the germ jet at its lift and input. With finitely many terms and words one constant serves, and by contradiction one
level serves the family at the angle `θ`, the weight `A₁`, the power `K₁` and the rate `c₀`. The two named premises of
the induction (the values at the read first-negative labels of the packets of the words, and the data of those packets)
enter through the premises of the decay along the sequences of the family.
Source: `04-calculus.tex:494–537,541–557`, the induction on the derivative order `04-calculus.tex:513–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The child of a zero prefix at a negative term is first-negative. -/
private theorem snoc_zero_firstNegative {d : ℕ} {a : ℝ} (ha : a < 0) :
    Hilbert16.CleanRoom.FirstNegative (Fin.snoc (0 : Space d) a : Space (d + 1)) := by
  refine ⟨Fin.last d, fun i hi => ?_, by rw [Fin.snoc_last]; exact ha⟩
  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
  rw [Fin.snoc_castSucc]
  rfl

/-- A nonpositive child of a zero prefix is within every nonnegative cap. -/
private theorem snoc_zero_coordsLE {d : ℕ} {B a : ℝ} (hB : 0 ≤ B) (ha : a ≤ 0) :
    Hilbert16.CleanRoom.CoordsLE B (Fin.snoc (0 : Space d) a : Space (d + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact ha.trans hB
  | cast i' => rw [Fin.snoc_castSucc]; exact hB

/-- A word of a request is within the bound of the lengths of its words. -/
private theorem word_length_le_wordBound {w : List (ComplexDerivativeSlot (n + k))} (hw : w ∈ R.derivatives) :
    w.length ≤ OwningSymbols.wordBound R := by
  unfold OwningSymbols.wordBound
  exact Finset.le_sup (f := List.length) hw

/-- **The deleted children along every word along one sequence, from the derivative chain.** At a zero-prefix transition
before the last band of a family with differentiated bounds, along a sequence of members and points of the admitted
fringe, the premises of the decay at one exponent `A` with growth exponent `G ≥ 0` for a derivative chain of a packet
pruned at its zero prefixes, at the lifts and inputs of the members along a subsequence and the scale of the join cost,
give the decay of the deleted children along every requested word at every rate `c₀ ≤ A - L G`. -/
theorem childDecayAlongWordsAt_of_decayAlongAt {hm : 0 < m} (Dc : DerivativeChain C hm) (pruned : ZeroPrefixPruned C)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : t.band.val + 1 < m) (hzero : t.prefixValues = 0)
    {Aexp G c₀ : ℝ} (hG : 0 ≤ G) (hc₀ : c₀ ≤ Aexp - (OwningSymbols.wordBound R : ℝ) * G)
    (i : ℕ → ι) (z : ℕ → ℂ) (hz : ∀ q, z q ∈ (A.test (i q)).admittedRegion B.threshold t.sign t.band .fringe)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (along : Dc.DecayAlongAt (OwningSymbols.wordBound R) Aexp G t.sign ⟨t.band.val + 1, by omega⟩
      (fun q => (E (i (ψ q))).lift t.sign ⟨t.band.val + 1, hp⟩) (fun q => (A.test (i (ψ q))).input (z (ψ q)))
      (fun q => (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)) :
    ChildDecayAlongWordsAt A E t (B.transition t ht).truncation.terms i z c₀ := by
  classical
  have hZ : ∀ᶠ q in atTop, 0 ≤ (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re :=
    Eventually.of_forall fun q => joinCost_nonneg_of_mem_room _ (hz (ψ q)).1.1
  apply childDecayAlongWordsAt_of_each A E t _ i z c₀ ψ hψ
  intro a ha hneg u hu
  have hlen : u.length ≤ OwningSymbols.wordBound R := word_length_le_wordBound hu
  have hachild : a ∈ C.tree.children t.sign t.band 0 := by
    have h := (((B.transition t ht).truncation.exact_terms a).mp ha).1
    rw [hzero] at h
    exact h
  have hreach : reachableRawPrefix C.tree t.sign (Nat.succ_le_of_lt t.band.isLt)
      (Fin.snoc (0 : Space t.band.val) a : Space (t.band.val + 1)) :=
    (reachableRawPrefix_snoc_iff C.tree t.sign t.band 0 a _).mpr ⟨pruned t.sign t.band a hachild, hachild⟩
  have hdec := Dc.decayAt_negative (OwningSymbols.wordBound R) t.sign ⟨t.band.val + 1, by omega⟩
    (fun q => (E (i (ψ q))).lift t.sign ⟨t.band.val + 1, hp⟩) (fun q => (A.test (i (ψ q))).input (z (ψ q)))
    (fun q => (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) hG hZ
    along.1 along.2.1 along.2.2 u [] (Fin.snoc (0 : Space t.band.val) a) (by simpa using hlen)
    (by rw [Dc.empty]; exact hreach) (snoc_zero_firstNegative hneg)
    (snoc_zero_coordsLE (Dc.readCap_nonneg _ _) hneg.le)
  rw [Dc.empty] at hdec
  obtain ⟨M, hM⟩ := hdec
  refine ⟨max M 0, (hM.and hZ).mono fun q hq => ?_⟩
  obtain ⟨hq, hZq⟩ := hq
  have hcu : c₀ ≤ Aexp - (u.length : ℝ) * G := by
    have : (u.length : ℝ) * G ≤ (OwningSymbols.wordBound R : ℝ) * G :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hG
    linarith
  have hexp : Real.exp (-(Aexp - (u.length : ℝ) * G) * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) ≤
      Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hcu hZq]
  have hdom : z (ψ q) ∈ (E (i (ψ q))).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
    ((B.transition t ht).evaluation (i (ψ q))).atom_domains _
      (mem_atoms_transition_child t.sign t.band t.prefixValues _ (Finset.mem_toList.mpr ha)) (hz (ψ q))
  rw [hzero] at hdom
  rw [hzero, Hilbert16.CleanRoom.evaluation_jet_eq_germJet _ hdom u]
  have hlift : ((E (i (ψ q))).raw t.sign (PacketLabel.child t.band 0 a)).lift =
      (E (i (ψ q))).lift t.sign ⟨t.band.val + 1, hp⟩ :=
    (E (i (ψ q))).raw_lift t.sign ⟨t.band.val + 1, hp⟩ _
  rw [hlift]
  calc ‖Hilbert16.CleanRoom.germJet (C.raw t.sign (PacketLabel.child t.band 0 a))
        ((E (i (ψ q))).lift t.sign ⟨t.band.val + 1, hp⟩) ((A.test (i (ψ q))).input (z (ψ q))) u‖
      ≤ M * Real.exp (-(Aexp - (u.length : ℝ) * G) * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) := hq
    _ ≤ max M 0 * Real.exp (-(Aexp - (u.length : ℝ) * G) * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max M 0 * Real.exp (-c₀ * (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re) :=
        mul_le_mul_of_nonneg_left hexp (le_max_right _ _)

/-- The premise of the induction along the sequences of one family (named premise): along every sequence of members and
points of the inner parts at `θ`, `A₁` and `K₁`, past the levels of the bounds' threshold and at least `D₀` past the
cuts, a subsequence on which the derivative chain has the premises of the decay at the exponent `A` with growth exponent
`G`, at the lifts and inputs of the members and the scale of the join cost. Its values part is paid by the leaf at the
read first-negative labels of the packets of the words (each on its own chain along the label's prefix and its own
datum). -/
def ChainDecayAlongFamily {hm : 0 < m} (Dc : DerivativeChain C hm) (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m)
    (hp : t.band.val + 1 < m) (Aexp G θ A₁ K₁ D₀ : ℝ) : Prop :=
  ∀ (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, z q ∈ (A.test (i q)).admittedRegion (leafThreshold B.threshold q) t.sign t.band .fringe ∧
      (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
      InnerVerticalAt (A.test (i q)) θ A₁ K₁ t.sign t.band (z q)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Dc.DecayAlongAt (OwningSymbols.wordBound R) Aexp G t.sign ⟨t.band.val + 1, by omega⟩
        (fun q => (E (i (ψ q))).lift t.sign ⟨t.band.val + 1, hp⟩) (fun q => (A.test (i (ψ q))).input (z (ψ q)))
        (fun q => (A.test (i (ψ q))).path.joinCost t.band (z (ψ q)).re)

/-- **The deleted children of one family along every requested word, from the derivative chain.** At a zero-prefix
transition before the last band of a family with differentiated bounds, of a packet pruned at its zero prefixes, the
premise of the induction along the sequences of the family at the exponent `A` and growth exponent `G ≥ 0` gives, at
every rate `c₀ ≤ A - L G`, one level `q` at which the deleted children decay along every requested word on the inner
part at `θ`, `A₁` and `K₁` past `D₀`, with the constant `q + 1`. -/
theorem zeroSubtreeChildDecayInnerPastPower_of_chainDecay {hm : 0 < m} (Dc : DerivativeChain C hm)
    (pruned : ZeroPrefixPruned C) (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ R.transitions) (hp : t.band.val + 1 < m)
    (hzero : t.prefixValues = 0) {Aexp G c₀ θ A₁ K₁ D₀ : ℝ} (hG : 0 ≤ G)
    (hc₀ : c₀ ≤ Aexp - (OwningSymbols.wordBound R : ℝ) * G)
    (chain : ChainDecayAlongFamily Dc A E B t hp Aexp G θ A₁ K₁ D₀) :
    ∃ q : ℕ, ZeroSubtreeChildDecayInnerPastPower A E t (B.transition t ht).truncation.terms θ A₁ K₁ c₀
      ((q : ℝ) + 1)
      (leafThreshold B.threshold q) D₀ := by
  apply zeroSubtreeChildDecayInnerPastPower_of_sequences A E t _ θ A₁ K₁ c₀ (leafThreshold B.threshold) D₀
  intro i z hz
  obtain ⟨ψ, hψ, hal⟩ := chain i z hz
  have hzB : ∀ q, z q ∈ (A.test (i q)).admittedRegion B.threshold t.sign t.band .fringe := fun q =>
    ⟨(hz q).1.1, (hz q).1.2.1, fun e he => (hz q).1.2.2 e (List.mem_append_left _ he)⟩
  exact childDecayAlongWordsAt_of_decayAlongAt Dc pruned A E B ht hp hzero hG hc₀ i z hzB ψ hψ hal

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.childDecayAlongWordsAt_of_decayAlongAt
#print axioms Hilbert16.CleanRoom.Cleanup.ChainDecayAlongFamily
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildDecayInnerPastPower_of_chainDecay
