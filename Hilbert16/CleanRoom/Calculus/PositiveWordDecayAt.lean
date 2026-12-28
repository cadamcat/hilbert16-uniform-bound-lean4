import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveGrowthExponent
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositivePrefixSource
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The decay of the deleted terms from one exponent per label

Fast decay of the deleted terms along a word asks decay at every exponent `a`. For one `a` the decay of the chain reads
only finitely many symbol jets (the second labels of the product fibers of the reachable zero and negative labels read,
within the caps of the chain, for the words shorter than the bound, along words not longer than the bound); they grow at
one common exponent `G ≥ 0` (`DerivativeChain.exists_growth_exponent`). The raw values at the finitely many reachable
negative labels read then need decay at the one exponent `a + (L + 1) G` only (`DerivativeChain.decayAt_word_of`).
Along the inside points these values are read jointly: along every subsequence, one further subsequence on which all of
them decay at the exponent asked. Source: `04-calculus.tex:494–534`, the finitely
many relevant terms at a fixed budget (`04-calculus.tex:515–519`); `03-separation.tex:1128–1209`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {Lf Lc : ℝ}

namespace DerivativeChain

variable {hm : 0 < m}

/-- Fast decay of the deleted terms along a word of length at most `L`, from representatives at the reachable zero and
negative labels read, decay of the raw values at the reachable negative labels read at every exponent, and exponential
growth of the finitely many symbol jets read, when the scale is eventually nonnegative: for each exponent `a` the jets grow at one `G ≥ 0`, and the values are read at `a + (L + 1) G`
only. -/
theorem fastDecay_word_of_at (Dc : DerivativeChain C hm) {L : ℕ} {sign : Bool} {e : Fin (m + 1)} {t : ℕ → Tag}
    {x : ℕ → ComplexSpace (n + k)} {Z : ℕ → ℝ} (branches : ZeroPrefixBranches C) (hZ : ∀ᶠ q in atTop, 0 ≤ Z q)
    (reps : ∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q)))
    (values : ∀ A : ℝ, ∀ w (α : Space e.val), w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → FirstNegative α → Dc.ReadLabel L α →
      DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z)
    (growth : ∀ w slot (q : Fin m), w.length < L → q ∈ mixedBands hm e → ∀ α : Space e.val,
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
        (prefixFamily (Dc.symbols w slot q) q 0) sign e α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
        ExpGrowth (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word.length ≤ L) :
    FastDecay (fun q => germJet ((Dc.packet word).raw sign ⟨e, 0⟩) (t q) (x q) [] -
      germJet (C.raw sign ⟨e, 0⟩) (t q) (x q) word) Z := by
  intro a
  obtain ⟨G, hG, hGall⟩ := Dc.exists_growth_exponent L sign e t x Z hZ growth
  have h := Dc.decayAt_word_of (A := a + ((L : ℝ) + 1) * G) (zeroReach_of_branches branches sign e) hG hZ
    ⟨reps, values _, hGall⟩ word hword
  have ha : a + ((L : ℝ) + 1) * G - ((L : ℝ) + 1) * G = a := by ring
  rw [ha] at h
  exact h

/-- The order of the choices for one sequence: first one growth exponent `G ≥ 0` for the finitely many symbol jets
read, then for every exponent `A` the values at the reachable negative labels read, decaying at
`A`, give the decay of the deleted terms at `A - (L + 1) G`. -/
theorem exists_growth_then_decayAt (Dc : DerivativeChain C hm) {L : ℕ} {sign : Bool} {e : Fin (m + 1)} {t : ℕ → Tag}
    {x : ℕ → ComplexSpace (n + k)} {Z : ℕ → ℝ} (branches : ZeroPrefixBranches C) (hZ : ∀ᶠ q in atTop, 0 ≤ Z q)
    (reps : ∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q)))
    (growth : ∀ w slot (q : Fin m), w.length < L → q ∈ mixedBands hm e → ∀ α : Space e.val,
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
        (prefixFamily (Dc.symbols w slot q) q 0) sign e α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
        ExpGrowth (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ A : ℝ, (∀ w (α : Space e.val), w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → FirstNegative α → Dc.ReadLabel L α →
      DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z) →
      ∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ L →
        DecayAt (A - ((L : ℝ) + 1) * G) (fun q => germJet ((Dc.packet word).raw sign ⟨e, 0⟩) (t q) (x q) [] -
          germJet (C.raw sign ⟨e, 0⟩) (t q) (x q) word) Z := by
  obtain ⟨G, hG, hGall⟩ := Dc.exists_growth_exponent L sign e t x Z hZ growth
  exact ⟨G, hG, fun A values word hword =>
    Dc.decayAt_word_of (zeroReach_of_branches branches sign e) hG hZ ⟨reps, values, hGall⟩ word hword⟩

end DerivativeChain

variable {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- The raw values at the negative labels at the inside points of a configuration, read jointly at one exponent (named
premise): along every sequence of inside points of one side and band ready at the levels `q`, for every band `r` from
that band on, every exponent `A` and every subsequence, one further subsequence along which the raw values of the
packets of the derivative chain at the words up to the bound of the lengths of the words of the request, at their
reachable negative labels read of the band, are at most `M exp (-A Re Z_r)`. -/
def InsideValuesAt (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∀ r : Fin m, j ≤ r → ∀ (A : ℝ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ (w : List (ComplexDerivativeSlot (n + k))) (α : Space j.val), w.length ≤ wordBound c.request' →
        reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) α → FirstNegative α →
        Dc.ReadLabel (wordBound c.request') α → ∃ M : ℝ, ∀ᶠ q in atTop,
          ‖germJet ((Dc.packet w).raw sign ⟨j.castSucc, α⟩) ((c.O.evaluation (i (φ (ψ q)))).lift sign j)
            ((c.O.family.test (i (φ (ψ q)))).input (z (φ (ψ q)))) []‖ ≤
          M * Real.exp (-A * (((c.O.family.test (i (φ (ψ q)))).geometry.determination sign j).scale r
            (z (φ (ψ q)))).re)

/-- The growth of the symbol jets read by the decay at the inside points of a configuration (named premise): along
every sequence of inside points of one side and band ready at the levels `q`, at the scale of every band from that band
on, the jets of the symbols at the second labels of the product fibers of the reachable zero and negative labels of the
band read, for the words shorter than the bound of the lengths of the words of the request, along
words not longer than that bound, grow at most exponentially. -/
def InsideFiberGrowth (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    ∀ r : Fin m, j ≤ r →
    ∀ (w : List (ComplexDerivativeSlot (n + k))) slot (l : Fin m), w.length < wordBound c.request' →
      l ∈ mixedBands hm j.castSucc → ∀ α : Space j.val, (α = 0 ∨ FirstNegative α) → Dc.ReadLabel (wordBound c.request') α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 l)
        (prefixFamily (Dc.symbols w slot l) l 0) sign j.castSucc α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ wordBound c.request' →
        ExpGrowth (fun q => germJet ((Dc.symbols w slot l).raw sign ⟨j.castSucc, p.val.2⟩)
          ((c.O.evaluation (i q)).lift sign j) ((c.O.family.test (i q)).input (z q)) u)
          (fun q => (((c.O.family.test (i q)).geometry.determination sign j).scale r (z q)).re)

/-- The decay of the deleted terms at the inside points of a configuration from the raw values at the negative labels
read jointly at one exponent, the representatives of the derivative raws and the growth of the symbol jets read.
Source: `04-calculus.tex:494–534`; `03-separation.tex:1128–1209`. -/
theorem CoreConfiguration.insideWordDecay_of_valuesAt (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) (branches : ZeroPrefixBranches C) {far : RateThreshold m}
    (values : InsideValuesAt c Dc far Lf) (reps : InsideChainRepresentatives c Dc far)
    (growth : InsideFiberGrowth c Dc far) : InsideWordDecay c Dc far Lf := by
  intro sign j i z inside ready lead r hjr word hword
  have hZ : ∀ᶠ q in atTop, 0 ≤ (((c.O.family.test (i q)).geometry.determination sign j).scale r (z q)).re :=
    Filter.Eventually.of_forall fun q => ((c.O.family.test (i q)).geometry.scale_re_positive hjr (inside q).1.1).le
  refine Dc.fastDecay_word_of_at branches hZ
    (fun w slot α _ hα _ hreach => reps sign j i z inside ready w slot α hα hreach)
    (fun A w α hw hreach hneg hnp => DecayAt.of_subseq fun φ hφ => ?_)
    (fun w slot l hw hl α hα hnp hreach p u hu => growth sign j i z inside ready r hjr w slot l hw hl α hα hnp hreach p u hu)
    word hword
  obtain ⟨ψ, hψ, per⟩ := values sign j i z inside ready lead r hjr A φ hφ
  exact ⟨ψ, hψ, per w α hw hreach hneg hnp⟩

/-- The raw values at the negative labels read jointly at one exponent, from their fast decay along the whole sequence
(the prefixed leaves read one at a time). -/
theorem CoreConfiguration.insideValuesAt_of_prefixSource (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (source : InsidePrefixSource c Dc far Lf) : InsideValuesAt c Dc far Lf := by
  intro sign j i z inside ready lead r hjr A φ hφ
  refine ⟨id, strictMono_id, fun w α hw hreach hneg _ => ?_⟩
  obtain ⟨M, hM⟩ := c.negativeValues_of_prefixSource Dc cover source sign j i z inside ready lead r hjr w hw α
    hreach hneg A
  exact ⟨M, hφ.tendsto_atTop.eventually hM⟩

#print axioms DerivativeChain.fastDecay_word_of_at
#print axioms DerivativeChain.exists_growth_then_decayAt
#print axioms CoreConfiguration.insideWordDecay_of_valuesAt
#print axioms CoreConfiguration.insideValuesAt_of_prefixSource

end Hilbert16.CleanRoom
