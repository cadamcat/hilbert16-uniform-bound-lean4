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
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveNegativePrefix
import Hilbert16.CleanRoom.Calculus.PositivePrefixSource
import Hilbert16.CleanRoom.Calculus.PositiveReadBound
import Hilbert16.CleanRoom.Calculus.PositiveReadPlace
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Values and bounds read on placed terminal families along one sequence

Along one sequence of usable target points of a band `b` of the response, terminal families at the leaves read by the
chain, anchored at the points, with the clauses of the source and the points placed on their isolated tests, give:
the raw values of the packets of the chain at the reachable negative labels read decay at the
exponent `A` of their prefixed leaves (`CoreConfiguration.valuesAt_of_placed`); and with the deleted terms bounded, the
word jets of the zero-prefix raw of `b` of the response are eventually bounded (`CoreConfiguration.bounded_of_zeroPlaced`).
No position of the points against the fringe of `b` is used, so the band may be the band of the points or the band
before it. Source: `03-separation.tex:1128–1209,1335–1354`; `04-calculus.tex:494–537,561–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- Terminal families at the prefixed leaves of the reachable negative labels read of a band
`b`, for the packets of the chain at the words of length at most `L`, with the exponent `A` at a band `r` from `b` on,
anchored at the points of a sequence, with the clauses of the source and the points placed. -/
def PrefixLeavesPlaced (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm) (L : ℕ) (A : ℝ)
    (sign : Bool) (b r : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ) : Prop :=
  ∀ (w : List (ComplexDerivativeSlot (n + k))) (α : Space b.val), w.length ≤ L →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α → FirstNegative α →
    Dc.ReadLabel L α →
    ∃ (p : Fin m) (last : p.val + 1 = m) (ell : Space m) (e : ℝ)
      (T : ControlledTerminalFamily (Dc.data w).pathSupply p ell e last),
      b ≤ p ∧ prefixCoefficients ell b = α ∧
      ((r < p ∧ (∀ i', b ≤ i' → i' < p → ell i' = (Pi.single r A : Space m) i') ∧ e = 0) ∨
        (r = p ∧ (∀ i', b ≤ i' → i' < p → ell i' = 0) ∧ e = A)) ∧
      ∀ q, (z q).re = T.anchor q ∧
        SourcePointClauses (c.O.family.test (i q)) (c.O.evaluation (i q)) (T.isolated q) sign b (z q) α ∧
        TerminalPlace (T.isolated q) sign b (z q)

/-- A terminal family at the zero leaf of the packet of a word, anchored at the points of a sequence, with the clauses
of the source and the points placed. -/
def ZeroLeafPlaced (c : CoreConfiguration D continuation room words) (Dc : DerivativeChain C hm)
    (word : List (ComplexDerivativeSlot (n + k))) (sign : Bool) (b : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ) : Prop :=
  ∃ (p : Fin m) (last : p.val + 1 = m) (T : ControlledTerminalFamily (Dc.data word).pathSupply p (0 : Space m) 0 last),
    b ≤ p ∧ ∀ q, (z q).re = T.anchor q ∧
      SourcePointClauses (c.O.family.test (i q)) (c.O.evaluation (i q)) (T.isolated q) sign b (z q) 0 ∧
      TerminalPlace (T.isolated q) sign b (z q)

/-- Along usable target points of a band `b` with small errors of the members eventually, the placed prefixed leaves
give the decay at their exponent `A` of the raw values at the reachable negative labels read,
at the scale of the band `r` of the exponent. -/
theorem CoreConfiguration.valuesAt_of_placed (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {L : ℕ} {A : ℝ} {sign : Bool} {b r : Fin m} (hbr : b ≤ r) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (leaves : PrefixLeavesPlaced c Dc L A sign b r i z)
    (w : List (ComplexDerivativeSlot (n + k))) (α : Space b.val) (hw : w.length ≤ L)
    (hreach : reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp b.castSucc.isLt) α)
    (hneg : FirstNegative α) (hnp : Dc.ReadLabel L α) :
    DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨b.castSucc, α⟩) ((c.O.evaluation (i q)).lift sign b)
      ((c.O.family.test (i q)).input (z q)) [])
      (fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale r (z q)).re) := by
  obtain ⟨p, last, ell, e, T, hbp, hpre, shape, per⟩ := leaves w α hw hreach hneg hnp
  subst hpre
  have domain : ∀ q, z q ∈ T.domain q := fun q => by
    refine ⟨⟨sign, (per q).2.2.1⟩, ?_⟩
    show T.left q < (z q).re
    rw [(per q).1]
    linarith [T.window_room q]
  have selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q) := fun q =>
    terminal_value_eq_isolated T q sign (per q).2.2.1.1
  have conclude : ∀ M : ℝ, (∀ᶠ q in atTop,
      ‖(((T.isolated q).next.evaluation ()).raw sign ⟨b.castSucc, prefixCoefficients ell b⟩).jet [] (z q)‖ ≤
        M * Real.exp (-A * (((T.isolated q).next.test.geometry.determination sign b).scale r (z q)).re)) →
      DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨b.castSucc, prefixCoefficients ell b⟩)
        ((c.O.evaluation (i q)).lift sign b) ((c.O.family.test (i q)).input (z q)) [])
        (fun q => (((c.O.family.test (i q)).geometry.determination sign b).scale r (z q)).re) := fun M hM =>
    ⟨M, (hM.and errO).mono fun q hq => by
      have cl := c.supplyClauses_of_placed Dc cover w (T.isolated q) (usable q) (target q) hq.2 (per q).2.1
      have h := hq.1
      rwa [cl.2.2.2.1, cl.2.2.2.2.2 r] at h⟩
  rcases shape with ⟨hrp, later, rfl⟩ | ⟨rfl, later, rfl⟩
  · obtain ⟨M, hM⟩ := exists_raw_le_of_prefix_single T sign hbr hrp later z domain selects
      (fun q => (per q).2.2.2.1) (fun q => (per q).2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2)
      (fun q => (per q).2.2.2.2.2.1) (fun q => (per q).2.1.2.2.2.2.2.2.1 (z q) (per q).2.2.1.1) (fun q => (per q).2.1.2.2.2.2.2.2.2.1)
    exact conclude M hM
  · obtain ⟨M, hM⟩ := exists_raw_le_of_prefix T sign hbp later z domain selects
      (fun q => (per q).2.2.2.1) (fun q => (per q).2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2)
      (fun q => (per q).2.2.2.2.2.1) (fun q => (per q).2.1.2.2.2.2.2.2.1 (z q) (per q).2.2.1.1) (fun q => (per q).2.1.2.2.2.2.2.2.2.1)
    exact conclude M hM

/-- Along usable target points of a band `b` with small errors of the members eventually, the placed zero leaf of a word
and bounded deleted terms bound the word jets of the zero-prefix raw of `b` of the response. -/
theorem CoreConfiguration.bounded_of_zeroPlaced (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    (cover : ∀ i z, ForwardTarget c.A far i z →
      (c.O.family.test i).CoverAt (c.O.evaluation i).domain (c.O.evaluation i).backgroundRawDomain z)
    {word : List (ComplexDerivativeSlot (n + k))} {sign : Bool} {b : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (usable : ∀ q, z q ∈ usablePacketBand (c.O.family.test (i q)) sign b)
    (target : ∀ q, ForwardTarget c.A far (i q) (z q))
    (errO : ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10)
    (zero : ZeroLeafPlaced c Dc word sign b i z)
    (deleted : ∃ B : ℝ, ∀ᶠ q in atTop,
      ‖germJet ((Dc.packet word).raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i q)).lift sign b)
          ((c.O.family.test (i q)).input (z q)) [] -
        germJet (C.raw sign ⟨b.castSucc, 0⟩) ((c.O.evaluation (i q)).lift sign b)
          ((c.O.family.test (i q)).input (z q)) word‖ ≤ B) :
    ∃ M : ℝ, ∀ᶠ q in atTop, ‖((c.O.evaluation (i q)).raw sign ⟨b.castSucc, 0⟩).jet word (z q)‖ ≤ M := by
  obtain ⟨p, last, T, hbp, per⟩ := zero
  obtain ⟨B, hB⟩ := deleted
  refine bounded_of_placed T sign b hbp z (fun q => (per q).1) (fun q => (per q).2.2)
    (fun q => (per q).2.1.2.2.2.2.2.2.1 (z q) (per q).2.2.1.1) (fun q => (per q).2.1.2.2.2.2.2.2.2.1)
    (fun q => ((c.O.evaluation (i q)).raw sign ⟨b.castSucc, 0⟩).jet word (z q))
    (fun q => ‖(((T.isolated q).next.evaluation ()).raw sign ⟨b.castSucc, 0⟩).jet [] (z q) -
      ((c.O.evaluation (i q)).raw sign ⟨b.castSucc, 0⟩).jet word (z q)‖) (B := B) ?_ (fun q => le_rfl)
  filter_upwards [hB, errO] with q hq herr
  have cl := c.supplyClauses_of_placed Dc cover word (T.isolated q) (usable q) (target q) herr (per q).2.1
  rw [cl.2.2.2.1, cl.2.2.2.2.1]
  exact hq

#print axioms CoreConfiguration.valuesAt_of_placed
#print axioms CoreConfiguration.bounded_of_zeroPlaced

end Hilbert16.CleanRoom
