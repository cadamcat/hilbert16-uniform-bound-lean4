import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionLate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionInverse
/-!
# Transitions of a stable jet after the leading band

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-! ### Individual late degrees vanish above one height, and the degree range is stable

`stablePrefixValue_late_eq_sum` writes a late prefix as a finite sum over the inverse-clock degrees,
but only from some height on. The transition estimates need two consequences it does not state: the
individual extractions vanish above one height, and the same finite sum can then be read off for
every larger cut. Both follow from the vanishing of the small-argument Taylor coefficients below the
inverse-clock degree: after the inverse index the inverse clock is an extracted argument, so the
value is its `d`-th power times an analytic factor, and every coefficient of an extracted
multi-index of lower inverse-clock entry vanishes. Source: `07-regular.tex:478–509`. -/

/-! ### The stable value as a power of the inverse clock times an analytic factor -/

/-- Case `t.band < σ(i)` of the jet bound for a present label after the leading node: the parent and the
children carry the same charge, so their band weights agree and the transition is a weighted sum over the
inverse-clock degrees of the per-degree transition bounds. Source: `07-regular.tex:459–509,535–557`. -/
private theorem stable_laterTransition_jets_beforeIndex
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : t.band.val < stableInverseIndex A) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_weighted X C hC A word R' T seed t ht hpres hj hσ

/-- Case `t.band = σ(i)` with a nonterminal child band: the parent is weighted and the children are, past the
inverse index, finite sums over degrees (`stablePrefixValue_late_eq_sum`). The weighted parent and the finite
children differ by a remainder that is doubly exponentially small in the charge. Source: `07-regular.tex:459–509`. -/
private theorem stable_laterTransition_jets_atIndex
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : t.band.val = stableInverseIndex A)
    (hnt : t.band.val + 1 ≠ m) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_inverse X C hC A word R' T seed t ht hpres hj hσ

/-- Case `t.band = σ(i)` at the last band: the parent is weighted as in the nonterminal case, and the children
are terminal, so their raw values are the leaf values on the plan room. The header sketch of
`stable_laterTransition_jets` does not cover this case: its case (d) assumes the parent is past the inverse index.
Source: `07-regular.tex:449–533`. -/
private theorem stable_laterTransition_jets_atIndex_terminal
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : t.band.val = stableInverseIndex A)
    (hnt : t.band.val + 1 = m) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_inverse X C hC A word R' T seed t ht hpres hj hσ

/-- Case `σ(i) < t.band` with a nonterminal child band: the parent and the children are finite sums over degrees
past the inverse index (`stablePrefixValue_late_eq_sum`), holomorphic on balls, and the jets follow from Cauchy
estimates (`complexIndependentJet_bound_of_ball`). Source: `07-regular.tex:459–509,535–557`. -/
private theorem stable_laterTransition_jets_afterIndex
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : stableInverseIndex A < t.band.val)
    (hnt : t.band.val + 1 ≠ m) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_late X C hC A word R' T seed t ht hpres hj hσ

/-- Case `σ(i) < t.band` at the last band: as the nonterminal case after `σ(i)`, with the children terminal, so
their raw values are the leaf values on the plan room. Source: `07-regular.tex:449–533`. -/
private theorem stable_laterTransition_jets_afterIndex_terminal
    (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : stableInverseIndex A < t.band.val)
    (hnt : t.band.val + 1 = m) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact stable_laterTransition_jets_late X C hC A word R' T seed t ht hpres hj hσ

/-- Jet bounds of the transition remainder of a re-evaluated stable jet at a
present label of a band `j` after the leading node: the first-index Taylor
extraction of the stable presentation at `j`. Its remainder consists of
current-first monomials, each of modulus `exp (-c Re Z_j)` on the owning fringe,
and children beyond the cutoff; the truncation weights `ψ (p_κ |q₀| - d)` are the
same on both sides before `σ(i)`, and at `σ(i)` the weighted series is replaced by
finitely many degrees at cost `C_J |h₀|^J`. Independent derivatives by Cauchy
estimates on complex balls (bidisks before `σ(i)`) of radius `exp (-C f_j)`.
Source: `07-regular.tex:459–509,535–557`. -/
theorem stable_laterTransition_jets (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  rcases lt_trichotomy t.band.val (stableInverseIndex A) with hlt | heq | hgt
  · exact stable_laterTransition_jets_beforeIndex X C hC A word R' T seed E' hT hE t ht hpres hj hlt
  · by_cases hnt : t.band.val + 1 = m
    · exact stable_laterTransition_jets_atIndex_terminal X C hC A word R' T seed E' hT hE t ht hpres hj heq hnt
    · exact stable_laterTransition_jets_atIndex X C hC A word R' T seed E' hT hE t ht hpres hj heq hnt
  · by_cases hnt : t.band.val + 1 = m
    · exact stable_laterTransition_jets_afterIndex_terminal X C hC A word R' T seed E' hT hE t ht hpres hj hgt hnt
    · exact stable_laterTransition_jets_afterIndex X C hC A word R' T seed E' hT hE t ht hpres hj hgt hnt

end Hilbert16.OneRateLayers
