import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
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
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveNegativePrefix
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideParts
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The raws at negative prefixes at the inside points from terminal families at prefixed leaves

The premises of the decay ask the raw values of the derivative packets at the reachable negative labels of a band to
decay fast along the inside points, at the scale of a band `r` from that band on. A leaf with that negative prefix, zero
up to the last band except one entry `a` at `r` (or the last exponent `a` when `r` is the last band), is negative, so
the chain to it exists with zero earlier subtrees; its terminal values are bounded on the inner terminal domains, and at
an inside point placed by the side point of the previous band the value is the raw at the prefix times `exp (a Z_r)`.
So the source of the prefixed leaves (one terminal family per sequence, per `a`, with the clauses of the source at the
raw label of the prefix) gives, along every subsequence, a further subsequence with the raw values at most
`M exp (-a Re Z_r)`, hence fast decay along the whole sequence.
Source: `03-separation.tex:1128–1209`; `04-calculus.tex:504–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The source of the prefixed leaves at the inside points of a configuration (named premise): for every packet of the derivative chain at a word no longer than the bound of the lengths of the words of
the request, every reachable negative prefix of a band, every band `r`
from that band on and every exponent `a`, along every sequence of inside points of one side and that band ready at the
levels `q`, a subsequence and one terminal family of that packet at a leaf with that prefix, zero up to the last band
except `a` at `r` (or last exponent `a` when `r` is the last band), anchored at the points, with the clauses of the
source at the raw label of the prefix. -/
def InsidePrefixSource (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ wordBound c.request' →
  ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) α → FirstNegative α →
    ∀ (r : Fin m), j ≤ r → ∀ (a : ℝ) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) →
    ∃ (ψ : ℕ → ℕ) (p : Fin m) (last : p.val + 1 = m) (ell : Space m) (e : ℝ)
      (T : ControlledTerminalFamily (Dc.data w).pathSupply p ell e last),
      StrictMono ψ ∧ j ≤ p ∧ prefixCoefficients ell j = α ∧
      ((r < p ∧ (∀ i', j ≤ i' → i' < p → ell i' = (Pi.single r a : Space m) i') ∧ e = 0) ∨
        (r = p ∧ (∀ i', j ≤ i' → i' < p → ell i' = 0) ∧ e = a)) ∧
      ∀ q, (z (ψ q)).re = T.anchor q ∧
        SourcePointClauses (c.O.family.test (i (ψ q))) (c.O.evaluation (i (ψ q))) (T.isolated q) sign j (z (ψ q)) α

/-- From the source of the prefixed leaves, at a far threshold at whose targets the response covers its demands: along
every sequence of inside points of one side and band ready at the levels `q`, the raw values of every packet of the
derivative chain at the reachable negative labels of that band decay fast at the scale of every band from that band on.
Source: `03-separation.tex:1128–1209`; `04-calculus.tex:504–534`. -/
theorem CoreConfiguration.negativeValues_of_prefixSource (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (source : InsidePrefixSource c Dc far Lf) (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q)) (r : Fin m) (hjr : j ≤ r)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ wordBound c.request') (α : Space j.val)
    (hreach : reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) α)
    (hneg : FirstNegative α) :
    FastDecay (fun q => germJet ((Dc.packet w).raw sign ⟨j.castSucc, α⟩) ((c.O.evaluation (i q)).lift sign j)
      ((c.O.family.test (i q)).input (z q)) [])
      (fun q => (((c.O.family.test (i q)).geometry.determination sign j).scale r (z q)).re) := by
  refine FastDecay.of_subseq fun a φ hφ => ?_
  have readyφ : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i (φ q))).path (z (φ q)).re := fun q =>
    rateGapLevelThreshold_ready_mono (by exact_mod_cast hφ.id_le q) (ready (φ q))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (c.eventually_side_parts one_pos (fun q => i (φ q)) (fun q => (z (φ q)).re) readyφ)
  obtain ⟨ψ, p, last, ell, e, T, hψ, hj, hpre, shape, per⟩ := source w hw sign j α hreach hneg r hjr a
    (fun q => i (φ (q + N))) (fun q => z (φ (q + N))) (fun q => inside (φ (q + N)))
    (fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (Nat.le_add_right q N).trans (hφ.id_le (q + N)))
      (ready (φ (q + N))))
    (fun q => lead _)
  subst hpre
  have clauses : ∀ q, _ := fun q => by
    obtain ⟨errO, -⟩ := hN (ψ q + N) (by omega)
      (((c.O.family.test (i (φ (ψ q + N)))).geometry).commonStart_lt_of_mem_room (inside (φ (ψ q + N))).1.1)
    exact c.supplyClauses_of_source Dc cover w (T.isolated q) hj (inside (φ (ψ q + N))) errO (per q).2
  have domain : ∀ q, z (φ (ψ q + N)) ∈ T.domain q := fun q => by
    refine ⟨⟨sign, (clauses q).2.2.2.2.2.2.2.1.1⟩, ?_⟩
    show T.left q < (z (φ (ψ q + N))).re
    rw [(per q).1]
    linarith [T.window_room q]
  have selects : ∀ q, T.value q (z (φ (ψ q + N))) = (T.isolated q).value sign (z (φ (ψ q + N))) := fun q =>
    terminal_value_eq_isolated T q sign (clauses q).2.2.2.2.2.2.2.1.1.1
  refine ⟨fun q => ψ q + N, fun x y hxy => Nat.add_lt_add_right (hψ hxy) N, ?_⟩
  have conclude : ∀ M : ℝ, (∀ᶠ q in atTop,
      ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet []
        (z (φ (ψ q + N)))‖ ≤
        M * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign j).scale r
          (z (φ (ψ q + N)))).re)) →
      ∃ M : ℝ, ∀ᶠ q in atTop,
        ‖germJet ((Dc.packet w).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩)
          ((c.O.evaluation (i (φ (ψ q + N)))).lift sign j) ((c.O.family.test (i (φ (ψ q + N)))).input
            (z (φ (ψ q + N)))) []‖ ≤
          M * Real.exp (-a * (((c.O.family.test (i (φ (ψ q + N)))).geometry.determination sign j).scale r
            (z (φ (ψ q + N)))).re) := fun M hM =>
    ⟨M, hM.mono fun q hq => by rwa [(clauses q).2.2.2.2.1, (clauses q).2.2.2.2.2.2.2.2 r] at hq⟩
  rcases shape with ⟨hrp, later, rfl⟩ | ⟨rfl, later, rfl⟩
  · obtain ⟨M, hM⟩ := exists_raw_le_of_prefix_single T sign hjr hrp later (fun q => z (φ (ψ q + N))) domain selects
      (fun q => (clauses q).2.2.2.2.2.2.2.1.2.1) (fun q => (clauses q).2.2.2.2.2.2.2.1.2.2.1)
      (fun q => (clauses q).2.2.2.2.2.2.2.1.2.2.2.2) (fun q => (clauses q).2.2.2.2.2.2.2.1.2.2.2.1)
      (fun q => (clauses q).2.2.2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2.2.2.1)
    exact conclude M hM
  · obtain ⟨M, hM⟩ := exists_raw_le_of_prefix T sign hj later (fun q => z (φ (ψ q + N))) domain selects
      (fun q => (clauses q).2.2.2.2.2.2.2.1.2.1) (fun q => (clauses q).2.2.2.2.2.2.2.1.2.2.1)
      (fun q => (clauses q).2.2.2.2.2.2.2.1.2.2.2.2) (fun q => (clauses q).2.2.2.2.2.2.2.1.2.2.2.1)
      (fun q => (clauses q).2.2.2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2.2.2.1)
    exact conclude M hM

#print axioms CoreConfiguration.negativeValues_of_prefixSource

/-- The representatives of the derivative raws at the inside points of a configuration (named premise): along every
sequence of inside points of one side and band ready at the levels `q`, every raw of a derivative packet at a reachable
zero or negative label of the band has eventually a representative at the lift of the band and the input. -/
def InsideChainRepresentatives (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (α : Space j.val),
      (α = 0 ∨ FirstNegative α) →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨j.castSucc, α⟩)
        ((c.O.evaluation (i q)).lift sign j) ((c.O.family.test (i q)).input (z q)))

/-- The growth of the symbol jets at the inside points of a configuration (named premise): along every sequence of
inside points of one side and band ready at the levels `q`, the jets of the symbols of the derivative chain at the
reachable labels of the band grow at most exponentially at the scale of every band from that band on. -/
def InsideSymbolGrowth (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (far : RateThreshold m) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint c.O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) →
    ∀ r : Fin m, j ≤ r →
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (l : Fin m)
      (γ : Space j.val), reachableRawPrefix (Dc.symbols w slot l).tree sign (Nat.lt_succ_iff.mp j.castSucc.isLt) γ →
      ∀ u : List (ComplexDerivativeSlot (n + k)),
        ExpGrowth (fun q => germJet ((Dc.symbols w slot l).raw sign ⟨j.castSucc, γ⟩)
          ((c.O.evaluation (i q)).lift sign j) ((c.O.family.test (i q)).input (z q)) u)
          (fun q => (((c.O.family.test (i q)).geometry.determination sign j).scale r (z q)).re)

/-- The premises of the decay at the inside points of a configuration from the source of the prefixed leaves, the
representatives of the derivative raws and the growth of the symbol jets. -/
theorem CoreConfiguration.insideChainDecay_of_parts (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    (source : InsidePrefixSource c Dc far Lf) (reps : InsideChainRepresentatives c Dc far)
    (growth : InsideSymbolGrowth c Dc far) : InsideChainDecay c Dc far Lf :=
  fun sign j i z inside ready lead r hjr =>
    ⟨fun w slot α _ hα hreach => reps sign j i z inside ready w slot α hα hreach,
      fun w α hw hreach hneg => c.negativeValues_of_prefixSource Dc cover source sign j i z inside ready lead r hjr w hw α
        hreach hneg,
      fun w slot l γ _ hreach u => growth sign j i z inside ready r hjr w slot l γ hreach u⟩

#print axioms CoreConfiguration.insideChainDecay_of_parts

end Hilbert16.CleanRoom
