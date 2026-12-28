import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveInsideClear
import Hilbert16.CleanRoom.Calculus.PositiveInsideLimit
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideTransfer
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # The inside value limit from a terminal supply of the inside points

The named premise of the inside placement by a second point: along every sequence of inside points of one side and band of
a response, ready at the levels `q`, a subsequence is carried by a terminal family with a real limit, anchored at the
real parts of the points, whose selected tests have at the points the same input and the same lifts of the bands up to
the band, the points in the room of the band of the narrowing, the narrowing at least twice as vertical at the band,
the second-point comparison below the band, small errors, the coupled window and the zero-prefix raw of the band.

From it the zero-prefix value of every inside point converges to the exponent-zero germ along every sequence ready at
the levels `q`: the points lie in the inner terminal domains clear of the selected previous collar, where the terminal
value is the raw of the band of the selected test, which is the raw of the response by the same input and lift.
Source: `03-separation.tex:106–112,1148–1166,1288–1299,1409–1427`; `04-calculus.tex:561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The terminal supply of the inside points of one side and band of a response (named premise, by a second point). -/
def InsideTerminalSupply (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) (far : RateThreshold m) :
    Prop :=
  ∀ (sign : Bool) (j : Fin m) (i : ℕ → ι) (z : ℕ → ℂ),
    (∀ q, InsidePoint O far (i q, sign, j) (z q)) →
    (∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re) →
    ∃ (ψ : ℕ → ℕ) (D : PacketData C) (V : PacketPathSupply C D) (p : Fin m) (last : p.val + 1 = m)
      (T : ControlledTerminalFamily V p (0 : Space m) 0 last) (t : Space n),
      StrictMono ψ ∧ TerminalWindowLimits T t ∧ TerminalOrdinaryWindow T t ∧ j ≤ p ∧
      ∀ q, (z (ψ q)).re = T.anchor q ∧
        z (ψ q) ∈ ((T.isolated q).narrowing.geometry.room sign j).domain ∧
        2 * ((T.isolated q).narrowing.geometry.epsilon j / (T.isolated q).next.test.path.rate j (z (ψ q)).re) ≤
          (O.family.test (i (ψ q))).geometry.epsilon j / (O.family.test (i (ψ q))).path.rate j (z (ψ q)).re ∧
        (O.family.test (i (ψ q))).geometry.error.value (z (ψ q)).re < 1 ∧
        (T.isolated q).narrowing.geometry.error.value (z (ψ q)).re ≤ 1 / 10 ∧
        SecondPointBelow (O.family.test (i (ψ q))).geometry (T.isolated q).next.test.geometry sign j (z (ψ q)) ∧
        (O.family.test (i (ψ q))).input (z (ψ q)) = (T.isolated q).next.test.input (z (ψ q)) ∧
        (∀ l : Fin m, l ≤ j →
          (O.evaluation (i (ψ q))).lift sign l = ((T.isolated q).next.evaluation ()).lift sign l) ∧
        (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z (ψ q)).re ∧
        z (ψ q) ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩

/-- Along a sequence of inside points of one side and band, ready at the levels `q`, a subsequence of the zero-prefix
values of the response converges to the exponent-zero germ at the inputs. -/
theorem exists_subseq_inside_value {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (supply : InsideTerminalSupply asked O far) (sign : Bool) (j : Fin m) (i : ℕ → ι)
    (z : ℕ → ℂ) (inside : ∀ q, InsidePoint O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re)
    (rawO : ∀ q, z q ∈ (O.evaluation (i q)).domain sign ⟨j.castSucc, 0⟩) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun q => ‖((O.evaluation (i (ψ q))).raw sign ⟨j.castSucc, 0⟩).jet [] (z (ψ q)) -
        ordinaryCoefficientExtension (C.coefficient true 0).value ((O.family.test (i (ψ q))).input (z (ψ q)))‖)
        atTop (𝓝 0) := by
  obtain ⟨ψ, D, V, p, last, T, t, hψ, limits, ordinaryWindow, hj, per⟩ := supply sign j i z inside ready
  have continuous := continuousAt_coefficient_of_window T ordinaryWindow
  refine ⟨ψ, hψ, ?_⟩
  have place : ∀ q, z (ψ q) ∈ terminalInnerSide (T.isolated q) sign ∧
      z (ψ q) ∈ ((T.isolated q).next.test.geometry.room sign j).domain ∧
      (j < p → signedHeight sign (z (ψ q)) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z (ψ q)).re -
        ((T.isolated q).next.test.geometry.room sign j).collarWidth (z (ψ q)).re) ∧
      z (ψ q) ∈ coupledDomain (T.isolated q).next.test.geometry sign p ∧
      (∀ h : 0 < j.val, z (ψ q) ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar) := by
    intro q
    obtain ⟨_, roomN, angle, errO, errN, second, input, lifts, _, _⟩ := per q
    obtain ⟨usable, outside, _⟩ := inside (ψ q)
    set Ot := O.family.test (i (ψ q))
    set I := T.isolated q
    have insideO : z (ψ q) ∈ (Ot.geometry.room sign j).domain := usable.1
    have hst : (Ot.geometry.room sign j).start < (z (ψ q)).re := insideO.1
    have hcw := (Ot.geometry.room sign j).collar_positive (z (ψ q)).re hst
    have belowO : signedHeight sign (z (ψ q)) ≤ (Ot.geometry.room sign j).good (z (ψ q)).re := by
      have := le_good_sub_of_not_fringe Ot usable outside
      linarith
    have cosO : Ot.geometry.epsilon j / Ot.path.rate j (z (ψ q)).re ≤ 1 := by
      rw [← Ot.geometry.good_equation sign j (z (ψ q)).re hst]
      exact Real.cos_le_one _
    have sameLog : (Ot.geometry.determination sign j).logarithm j (z (ψ q)) =
        (I.narrowing.geometry.determination sign j).logarithm j (z (ψ q)) := by
      rw [I.narrowing.logarithms sign j]
      exact logarithm_eq_of_same_input (O.evaluation (i (ψ q))) (I.next.evaluation ()) sign j (lifts j le_rfl) input
        insideO (I.narrowing.domains sign j roomN) j
    have sameBelow : ∀ h : 0 < j.val, z (ψ q) ∈ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        (Ot.geometry.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩ (z (ψ q)) =
          (I.next.test.geometry.determination sign ⟨j.val - 1, by omega⟩).logarithm ⟨j.val - 1, by omega⟩
            (z (ψ q)) := by
      intro h collar
      obtain ⟨colO, _⟩ := collar_of_secondPointBelow Ot.geometry I.next.test.geometry sign j second h insideO collar
      exact logarithm_eq_of_same_input (O.evaluation (i (ψ q))) (I.next.evaluation ()) sign ⟨j.val - 1, by omega⟩
        (lifts _ (show j.val - 1 ≤ j.val from Nat.sub_le _ _)) input colO.1 collar.1 _
    exact inside_point_on_terminal_clear I Ot.geometry sign j hj insideO belowO roomN sameLog angle cosO errO errN
      second sameBelow
  refine tendsto_inside_value_sub_target_clear T limits ordinaryWindow continuous sign j hj (fun q => z (ψ q))
    (fun q => ⟨⟨sign, (place q).1⟩, ?_⟩) (fun q => (per q).1)
    (fun q => terminal_value_eq_isolated T q sign (place q).1.1) (fun q => (place q).2.1) (fun q => (place q).2.2.1)
    (fun q => (place q).2.2.2.1) (fun q => (per q).2.2.2.2.2.2.2.2.1) (fun q => (per q).2.2.2.2.2.2.2.2.2)
    (fun q => (place q).2.2.2.2) (fun q => O.family.test (i (ψ q))) (fun q => O.evaluation (i (ψ q)))
    (fun q => (per q).2.2.2.2.2.2.2.1 j le_rfl) (fun q => (per q).2.2.2.2.2.2.1) (fun q => rawO (ψ q))
  show T.left q < (z (ψ q)).re
  rw [(per q).1]
  linarith [T.window_room q]

#print axioms exists_subseq_inside_value

/-- Along every sequence of inside points ready at the levels `q`, the zero-prefix values of the response are
eventually within `η` of the exponent-zero germ at the inputs. Source: `03-separation.tex:1409–1427`;
`04-calculus.tex:561–575`. -/
theorem eventually_inside_value_of_supply {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (supply : InsideTerminalSupply asked O far)
    (presence : ∀ i sign j z, InsidePoint O far (i, sign, j) z →
      z ∈ (O.evaluation i).domain sign ⟨j.castSucc, 0⟩)
    {η : ℝ} (hη : 0 < η) (x : ℕ → ι × Bool × Fin m) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint O far (x q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x q).1).path (z q).re) :
    ∀ᶠ q in atTop, ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet [] (z q) -
      complexIndependentJet [] (ordinaryCoefficientExtension (C.coefficient true 0).value)
        ((O.family.test (x q).1).input (z q))‖ ≤ η := by
  have hall : ∀ c : Bool × Fin m, ∀ᶠ q in atTop, (x q).2 = c →
      ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet [] (z q) -
        complexIndependentJet [] (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test (x q).1).input (z q))‖ ≤ η := by
    intro c
    refine eventually_of_further_subsequence (fun q => (x q).2 = c →
      ‖((O.evaluation (x q).1).raw (x q).2.1 ⟨(x q).2.2.castSucc, 0⟩).jet [] (z q) -
        complexIndependentJet [] (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test (x q).1).input (z q))‖ ≤ η) (fun φ hφ => ?_)
    have key : ∀ (y : ι × Bool × Fin m) (w : ℂ), y.2 = c →
        ‖((O.evaluation y.1).raw c.1 ⟨c.2.castSucc, 0⟩).jet [] w -
          ordinaryCoefficientExtension (C.coefficient true 0).value ((O.family.test y.1).input w)‖ ≤ η →
        ‖((O.evaluation y.1).raw y.2.1 ⟨y.2.2.castSucc, 0⟩).jet [] w -
          complexIndependentJet [] (ordinaryCoefficientExtension (C.coefficient true 0).value)
            ((O.family.test y.1).input w)‖ ≤ η := by
      rintro ⟨y₁, y₂⟩ w rfl h
      exact h
    by_cases hfreq : ∃ᶠ q in atTop, (x (φ q)).2 = c
    · obtain ⟨ψ₀, hψ₀, hc⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hx : ∀ q, x (φ (ψ₀ q)) = ((x (φ (ψ₀ q))).1, c.1, c.2) := fun q => Prod.ext rfl (hc q)
      have insideC : ∀ q, InsidePoint O far ((x (φ (ψ₀ q))).1, c.1, c.2) (z (φ (ψ₀ q))) := fun q => by
        rw [← hx q]
        exact inside _
      have readyC : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x (φ (ψ₀ q))).1).path (z (φ (ψ₀ q))).re :=
        fun q => rateGapLevelThreshold_ready_mono (by exact_mod_cast (hφ.comp hψ₀).id_le q) (ready _)
      obtain ⟨χ, hχ, lim⟩ := exists_subseq_inside_value supply c.1 c.2 (fun q => (x (φ (ψ₀ q))).1)
        (fun q => z (φ (ψ₀ q))) insideC readyC (fun q => presence _ _ _ _ (insideC q))
      refine ⟨ψ₀ ∘ χ, hψ₀.comp hχ, ?_⟩
      filter_upwards [(tendsto_order.1 lim).2 η hη] with q hq
      intro hcls
      exact key _ _ hcls hq.le
    · refine ⟨id, strictMono_id, ?_⟩
      rw [Filter.not_frequently] at hfreq
      filter_upwards [hfreq] with q hq h
      exact absurd h hq
  filter_upwards [Filter.eventually_all.2 hall] with q hq
  exact hq _ rfl

#print axioms eventually_inside_value_of_supply

end Hilbert16.CleanRoom
