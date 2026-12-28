import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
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
import Hilbert16.CleanRoom.Calculus.PositiveFreeLeaf
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The inside decay after a free derivative from a terminal family at a dummy leaf

The named premise of the inside part after a free derivative, by the side point of the previous band: along every
sequence of inside points of one side and a band at or before the node of the earliest free index, ready at the levels
`q`, a subsequence is carried by a terminal family of a packet (the derivative packet of the word) at a leaf whose
only exponent is a positive `a` at that node, anchored at the real parts of the points. At the points its selected
tests satisfy the clauses of the side point of the previous band, as for the ordinary words; the zero-prefix value of
the band of the selected test is the jet of the word of the zero-prefix raw of the response up to an error below a
constant times `exp (-a Re Z_l)`, and the logarithm of the node in the determination of the band agrees with that of
the response.

Then the bounded terminal values at the dummy leaf (its Cauchy windows; no limit and no ordinary window) bound the
jets of the word by a constant times `exp (-a Re Z_l)` with `Z_l` the scale of the node, which is the decay supply of
the inside points after a free derivative.
Source: `03-separation.tex:1288–1299,1409–1427`; `04-calculus.tex:588–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {Lf Lc : ℝ}

/-- The leaf supply of the inside points after a free derivative (named premise, by the side point of the previous
band). The leaf has one positive exponent `a` at the node of the earliest free index: in the prefix when the node is
before the last band, as the last exponent otherwise. -/
def InsideFreeLeafSupply (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) (far : RateThreshold m) (Lf : ℝ) :
    Prop :=
  ∀ word ∈ asked.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, j ≤ F.freeNode l ∧ InsidePoint O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead A (i q) (z q)) →
    ∃ (ψ : ℕ → ℕ) (Tag' : Type) (C' : PacketCore Tag' F n b) (D : PacketData C') (V : PacketPathSupply C' D)
      (p : Fin m) (last : p.val + 1 = m) (ell : Space m) (e a : ℝ) (T : ControlledTerminalFamily V p ell e last)
      (ε : ℕ → ℝ) (K : ℝ),
      StrictMono ψ ∧ 0 < a ∧
      ((F.freeNode l < p ∧ ell = Pi.single (F.freeNode l) a ∧ e = 0) ∨ (F.freeNode l = p ∧ ell = 0 ∧ e = a)) ∧
      (∀ᶠ q in atTop, ε q ≤ K * Real.exp (-a *
        (((O.family.test (i (ψ q))).geometry.determination sign j).scale (F.freeNode l) (z (ψ q))).re)) ∧
      ∀ q, (z (ψ q)).re = T.anchor q ∧
        z (ψ q) ∈ ((T.isolated q).narrowing.geometry.room sign j).domain ∧
        2 * ((T.isolated q).narrowing.geometry.epsilon j / (T.isolated q).next.test.path.rate j (z (ψ q)).re) ≤
          (O.family.test (i (ψ q))).geometry.epsilon j / (O.family.test (i (ψ q))).path.rate j (z (ψ q)).re ∧
        (O.family.test (i (ψ q))).geometry.error.value (z (ψ q)).re < 1 ∧
        (T.isolated q).narrowing.geometry.error.value (z (ψ q)).re ≤ 1 / 10 ∧
        ((O.family.test (i (ψ q))).geometry.determination sign j).logarithm j (z (ψ q)) =
          ((T.isolated q).next.test.geometry.determination sign j).logarithm j (z (ψ q)) ∧
        (∀ h : 0 < j.val, z (ψ q) ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) ∧
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z (ψ q)).re ∧
        z (ψ q) ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩ ∧
        ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z (ψ q)) -
          ((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ ε q ∧
        ((O.family.test (i (ψ q))).geometry.determination sign j).logarithm (F.freeNode l) (z (ψ q)) =
          ((T.isolated q).next.test.geometry.determination sign j).logarithm (F.freeNode l) (z (ψ q))

/-- The decay supply of the inside points after a free derivative from the leaf supply: the bounded terminal values at
the dummy leaf bound the jets of the word by `M exp (-a Re Z_l)` at the node `l` of the earliest free index, with `M` a
bound of the terminal values.
Source: `03-separation.tex:1409–1427`; `04-calculus.tex:588–605`. -/
theorem insideFreeDecaySupply_of_leaf {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (supply : InsideFreeLeafSupply asked O far Lf) : InsideFreeDecaySupply asked O far Lf := by
  intro word hword l earliest sign j i z inside ready lead
  obtain ⟨ψ, Tag', C', D, V, p, last, ell, e, a, T, ε, K, hψ, ha, shape, hεK, per⟩ :=
    supply word hword l earliest sign j i z inside ready lead
  have hjl : j ≤ F.freeNode l := (inside 0).1
  have hlp : F.freeNode l ≤ p := by
    rcases shape with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h.le
    · exact h.le
  have hj : j ≤ p := le_trans hjl hlp
  have place : ∀ q, z (ψ q) ∈ terminalInnerSide (T.isolated q) sign ∧
      z (ψ q) ∈ ((T.isolated q).next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign (z (ψ q)) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z (ψ q)).re -
        ((T.isolated q).next.test.geometry.room sign j).collarWidth (z (ψ q)).re) ∧
      z (ψ q) ∈ coupledDomain (T.isolated q).next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z (ψ q) ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) := by
    intro q
    obtain ⟨_, roomN, angle, errO, errN, sameLogN, side, _⟩ := per q
    obtain ⟨_, usable, outside, _⟩ := inside (ψ q)
    exact inside_place_of_side (T.isolated q) (O.family.test (i (ψ q))) sign j hj usable outside roomN angle errO
      errN sameLogN side
  have domain : ∀ q, z (ψ q) ∈ T.domain q := fun q => by
    refine ⟨⟨sign, (place q).1⟩, ?_⟩
    show T.left q < (z (ψ q)).re
    rw [(per q).1]
    linarith [T.window_room q]
  have selects : ∀ q, T.value q (z (ψ q)) = (T.isolated q).value sign (z (ψ q)) := fun q =>
    terminal_value_eq_isolated T q sign (place q).1.1
  have bound : ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z (ψ q))‖ ≤
        M * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign j).scale (F.freeNode l)
          (z (ψ q))).re) := by
    rcases shape with ⟨hrp, rfl, rfl⟩ | ⟨hrp, rfl, rfl⟩
    · exact exists_raw_le_of_single T sign hjl hrp (fun q => z (ψ q)) domain selects (fun q => (place q).2.1)
        (fun q => (place q).2.2.1) (fun q => (place q).2.2.2.2) (fun q => (place q).2.2.2.1)
        (fun q => (per q).2.2.2.2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2.2.2.1)
    · rw [hrp]
      exact exists_raw_le_of_last (fun _ _ => rfl) T sign hj (fun q => z (ψ q)) domain selects (fun q => (place q).2.1)
        (fun q => (place q).2.2.1) (fun q => (place q).2.2.2.2) (fun q => (place q).2.2.2.1)
        (fun q => (per q).2.2.2.2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2.2.2.1)
  obtain ⟨M, hM⟩ := bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.and hεK)
  refine ⟨fun q => ψ (q + N), M + K, a, F.freeNode l, fun x y hxy => hψ (by omega), ha, hjl, le_rfl, fun q => ?_⟩
  beta_reduce
  obtain ⟨h, hε⟩ := hN (q + N) (by omega)
  have happrox := (per (q + N)).2.2.2.2.2.2.2.2.2.1
  have hlog := (per (q + N)).2.2.2.2.2.2.2.2.2.2
  unfold BandDetermination.scale at h hε ⊢
  rw [← hlog] at h
  set E := Real.exp (-a * (Complex.exp (((O.family.test (i (ψ (q + N)))).geometry.determination sign j).logarithm
    (F.freeNode l) (z (ψ (q + N))))).re)
  set X := (((T.isolated (q + N)).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z (ψ (q + N)))
  set Y := ((O.evaluation (i (ψ (q + N)))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ (q + N)))
  calc ‖Y‖ = ‖X - (X - Y)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖X‖ + ‖X - Y‖ := norm_sub_le _ _
    _ ≤ M * E + K * E := add_le_add h (happrox.trans hε)
    _ = (M + K) * E := by ring

#print axioms insideFreeDecaySupply_of_leaf

end Hilbert16.CleanRoom
