import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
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
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideTerminal
import Hilbert16.CleanRoom.Calculus.PositiveInsideWords
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The inside bounds of the ordinary words without the ordinary window

The bounds inside the contours need no limit: the values of a terminal family are eventually bounded on its inner
domains (its Cauchy windows), and at an inside point placed by the side point of the previous band the value is the
zero-prefix raw of the band of the selected test. So the named premise for the bounds asks the terminal family of the
derivative packet of each ordinary word with the clauses of the side point at the points and the identity of the raws
up to an eventually bounded error, but no real limit, no ordinary window and no target identity. A sequence with unbounded jets has a subsequence of one
class along which they grow beyond every bound, while a further subsequence stays bounded.
Source: `03-separation.tex:1128–1209,1288–1299,1335–1354`; `04-calculus.tex:52–54,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {Lf Lc : ℝ}

/-- The bound supply of the inside points for every ordinary word (named premise, by the side point of the previous
band): as the terminal supply, without the real limit, the ordinary window and the target identity, and with the
identity of the raws up to an eventually bounded error. -/
def InsideBoundSupplyWords (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed)
    (far : RateThreshold m) (Lf : ℝ) : Prop :=
  ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word →
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re) →
    (∀ q : ℕ, Lf ≤ familyLead A (i q) (z q)) →
    ∃ (ψ : ℕ → ℕ) (Tag' : Type) (C' : PacketCore Tag' F n b) (D : PacketData C') (V : PacketPathSupply C' D)
      (p : Fin m) (last : p.val + 1 = m) (T : ControlledTerminalFamily V p (0 : Space m) 0 last) (ε : ℕ → ℝ) (B : ℝ),
      StrictMono ψ ∧ (∀ᶠ q in atTop, ε q ≤ B) ∧ j ≤ p ∧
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
          ((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ ε q

/-- Along a sequence of inside points of one side and band, ready at the levels `q`, the jets of an ordinary word of
the zero-prefix raws of the response are eventually bounded along a subsequence. -/
theorem exists_subseq_inside_jet_bounded {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (supply : InsideBoundSupplyWords asked O far Lf)
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives)
    (ordinary : OrdinaryDerivativeWord word) (sign : Bool) (j : Fin m) (i : ℕ → ι)
    (z : ℕ → ℂ) (inside : ∀ q, InsidePoint O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead A (i q) (z q)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))‖ ≤ M := by
  obtain ⟨ψ, Tag', C', D, V, p, last, T, ε, B, hψ, hεB, hj, per⟩ := supply word hword ordinary sign j i z inside ready lead
  have place : ∀ q, z (ψ q) ∈ terminalInnerSide (T.isolated q) sign ∧
      z (ψ q) ∈ ((T.isolated q).next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign (z (ψ q)) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z (ψ q)).re -
        ((T.isolated q).next.test.geometry.room sign j).collarWidth (z (ψ q)).re) ∧
      z (ψ q) ∈ coupledDomain (T.isolated q).next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z (ψ q) ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) := by
    intro q
    obtain ⟨_, roomN, angle, errO, errN, sameLogN, side, _⟩ := per q
    obtain ⟨usable, outside, _⟩ := inside (ψ q)
    exact inside_place_of_side (T.isolated q) (O.family.test (i (ψ q))) sign j hj usable outside roomN angle errO
      errN sameLogN side
  have domain : ∀ q, z (ψ q) ∈ T.domain q := fun q => by
    refine ⟨⟨sign, (place q).1⟩, ?_⟩
    show T.left q < (z (ψ q)).re
    rw [(per q).1]
    linarith [T.window_room q]
  obtain ⟨M, hM⟩ := exists_terminal_value_bound T
  refine ⟨ψ, hψ, M + B, ?_⟩
  filter_upwards [hM, hεB] with q hq hεq
  have hval := norm_terminal_value_sub_raw_le (T.isolated q) sign j hj (le_refl (0 : ℝ)) (place q).2.1
    (place q).2.2.1 (place q).2.2.2.1 (per q).2.2.2.2.2.2.2.1 (per q).2.2.2.2.2.2.2.2.1
    (fun h collar => absurd collar ((place q).2.2.2.2 h))
  have hTq := hq (z (ψ q)) (domain q)
  rw [terminal_value_eq_isolated T q sign (place q).1.1] at hTq
  have happrox := (per q).2.2.2.2.2.2.2.2.2
  set Y := ((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet word (z (ψ q))
  set X := (((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z (ψ q))
  have hX : ‖X‖ ≤ M := by
    calc ‖X‖ =
          ‖(T.isolated q).value sign (z (ψ q)) - ((T.isolated q).value sign (z (ψ q)) - X)‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖(T.isolated q).value sign (z (ψ q))‖ + ‖(T.isolated q).value sign (z (ψ q)) - X‖ := norm_sub_le _ _
      _ ≤ M + 0 := add_le_add hTq hval
      _ = M := add_zero M
  calc ‖Y‖ = ‖X - (X - Y)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖X‖ + ‖X - Y‖ := norm_sub_le _ _
    _ ≤ M + B := add_le_add hX (happrox.trans hεq)

/-- The bounds inside the contours along sequences, from the bound supply of the inside points for every ordinary
word: a sequence with unbounded jets has a subsequence of one class along which they grow beyond every bound, while a
further subsequence stays bounded. No ordinary window is used. Source: `03-separation.tex:1335–1354,1409–1427`;
`04-calculus.tex:52–54,561–571`. -/
theorem insideBoundSequences_of_boundSupply {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (common : CommonFar A far) (supply : InsideBoundSupplyWords asked O far Lf) :
    InsideBoundSequences asked O Lf := by
  refine ⟨far, common, fun word hword ordinary x z inside ready lead => ?_⟩
  by_contra hbound
  push Not at hbound
  have hfreq : ∀ r : ℕ, ∃ᶠ q in atTop,
      (r : ℝ) < ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet word (z q)‖ :=
    fun r => hbound r
  obtain ⟨φ, hφ, big⟩ := Filter.extraction_forall_of_frequently hfreq
  obtain ⟨c, hc⟩ := exists_frequently_class (fun q => (x (φ q)).2)
  obtain ⟨ψ₀, hψ₀, hcls⟩ := Filter.extraction_of_frequently_atTop hc
  have hx : ∀ q, x (φ (ψ₀ q)) = ((x (φ (ψ₀ q))).1, c.1, c.2) := fun q => Prod.ext rfl (hcls q)
  have insideC : ∀ q, InsidePoint O far ((x (φ (ψ₀ q))).1, c.1, c.2) (z (φ (ψ₀ q))) := fun q => by
    rw [← hx q]
    exact inside _
  have readyC : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x (φ (ψ₀ q))).1).path (z (φ (ψ₀ q))).re :=
    fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hφ.comp hψ₀).id_le q) (ready _)
  have leadC : ∀ q : ℕ, Lf ≤ familyLead A (x (φ (ψ₀ q))).1 (z (φ (ψ₀ q))) :=
    fun q => lead _
  obtain ⟨χ, hχ, M, bounded⟩ := exists_subseq_inside_jet_bounded supply hword ordinary c.1 c.2
    (fun q => (x (φ (ψ₀ q))).1) (fun q => z (φ (ψ₀ q))) insideC readyC leadC
  have grow : ∀ᶠ q : ℕ in atTop, M < (q : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨q, hb, hgrow⟩ := (bounded.and grow).exists
  have hb' : ‖((O.evaluation (x (φ (ψ₀ (χ q)))).1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word (z (φ (ψ₀ (χ q))))‖ ≤
      M := hb
  have hbig := big (ψ₀ (χ q))
  have hle : (q : ℝ) ≤ (ψ₀ (χ q) : ℝ) := by exact_mod_cast (hψ₀.comp hχ).id_le q
  have key : ∀ (y : ι × Bool × Fin m) (w : ℂ), y.2 = c →
      ‖((O.evaluation y.1).raw y.2.1 ⟨y.2.2.castSucc, 0⟩).jet word w‖ =
        ‖((O.evaluation y.1).raw c.1 ⟨c.2.castSucc, 0⟩).jet word w‖ := by
    rintro ⟨y₁, y₂⟩ w rfl
    rfl
  have heq := key (x (φ (ψ₀ (χ q)))) (z (φ (ψ₀ (χ q)))) (hcls (χ q))
  rw [heq] at hbig
  linarith

#print axioms exists_subseq_inside_jet_bounded
#print axioms insideBoundSequences_of_boundSupply

end Hilbert16.CleanRoom
