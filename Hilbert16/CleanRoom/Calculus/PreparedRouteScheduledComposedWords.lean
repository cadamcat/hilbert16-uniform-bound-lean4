import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSignedRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # Independent words of earlier readings at the actual suffix inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {U : ScheduledPreparedPosition source (E.n + E.k)} {V : ScheduledPreparedPosition source (D.n + D.k)}

/-- Read an earlier operand after evaluating the remaining maps at
the final independent inputs. Use ambient germs so the differentiated
comparison includes the directions held fixed on the slice.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–281,319–332`. -/
theorem composed_words (g : ScheduledPreparedRetention U.before V.before)
    {x : Space (D.n + D.k)} (admitted : x ∈ D.field.core.realDomain) (mem : V ∈ D.path)
    (inputs : ∀ j, p.AllWords x (fun y => g.project (V.input y) j) (fun y => U.input y j))
    {f : Space (V.before.n + V.before.k) → ℝ} {h : Space (U.before.n + U.before.k) → ℝ}
    (read : g.AllWords (V.input x) f h) :
    p.AllWords x (f ∘ V.input) (h ∘ U.input) := by
  have eq (j : Fin (U.before.n + U.before.k)) :
      ∀ᶠ y in 𝓝 x, g.project (V.input y) j = U.input (p.project y) j := (inputs j).1 []
  have atInput : ∀ᶠ z in 𝓝 (V.input x), f z = h (g.project z) := read.1 []
  apply p.allWords_of_germ
  filter_upwards [eventually_all.mpr eq,
    (D.position_analytic mem x admitted).continuousAt.tendsto.eventually atInput] with y on same
  exact same.trans (congrArg h (funext on))

/-- The same paired prefix is available both as an independent
chart and after the remaining suffix has been evaluated. -/
def PositionOnBall (sub : ℕ → ℕ) (N : ℕ) (ε r : ℝ)
    (U : ScheduledPreparedPosition source (E.n + E.k))
    (V : ScheduledPreparedPosition source (D.n + D.k)) : Prop :=
  ∃ (g : ScheduledPreparedRetention U.before V.before) (s : ℕ → ℕ),
    g.SameStage s g.SignedSlot ∧ p.sameInsertion g ∧ g.step U.instruction V.instruction ∧
    g.EarlierPairs s ∧ ∀ a ≥ N, s (V.index a) = U.index (sub a) ∧ g.WordRoom (V.index a) ε ∧
      ∀ x ∈ D.sourceBall r a, V.input x ∈ g.component (V.index a) ∧
        g.project (V.input x) = U.input (p.project x) ∧
        (∀ j, p.AllWords x (fun y => g.project (V.input y) j) (fun y => U.input y j)) ∧
        ∀ f h, g.AllWords (V.input x) f h → p.AllWords x (f ∘ V.input) (h ∘ U.input)

/-- Both radii are ordinary radii. They may shrink with a finite
calculation but require no loss in an exogenous numerical floor. -/
def RetestOnBalls (sub : ℕ → ℕ) : Prop :=
  ∃ (skip N : ℕ) (ε r : ℝ), skip ≤ 1 ∧ (skip = 1 → D.instructions[0]? = some .select) ∧
    0 < r ∧ r ≤ ε ∧ (∀ a ≥ N, p.WordRoom a ε) ∧
      List.Forall₂ (p.PositionOnBall sub N ε r) E.path (D.path.drop skip)

variable {sub : ℕ → ℕ} {compare : SlotComparison source}

/-- Choose the final radius together with all independent prefix
rooms, so that each actual suffix value can be used in the ordinary
comparison. This applies also at corrected references.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400,436–443,495–506`. -/
theorem retest_on_balls (paired : p.Chronological sub compare) (uncut : E.NoCut)
    (formation : Route.ScheduledPreparedFormationOn source) : p.RetestOnBalls sub := by
  obtain ⟨_, skip, N, ε, hskip, sel, hε, final, pairs⟩ := p.signed_retest paired formation uncut
  obtain ⟨r, hr, le, later⟩ := (paired.noCut uncut).prefix_ball ε hε
  obtain ⟨M, ball⟩ := eventually_atTop.mp later
  refine ⟨skip, max M N, ε, r, hskip, sel, hr, le,
    fun a ha => final a ((le_max_right _ _).trans ha), ?_⟩
  obtain ⟨length, each⟩ := List.forall₂_iff_get.mp pairs
  apply List.forall₂_iff_get.mpr
  refine ⟨length, fun j hu hv => ?_⟩
  let U := E.path.get ⟨j, hu⟩
  let V := (D.path.drop skip).get ⟨j, hv⟩
  have mem : V ∈ D.path := List.mem_of_mem_drop (List.get_mem _ _)
  obtain ⟨g, s, matched, ins, step, deep, read⟩ := each j hu hv
  refine ⟨g, s, matched, ins, step, deep, fun a ha => ?_⟩
  have hn := (le_max_right M N).trans ha
  obtain ⟨clock, prefixRoom, suffix⟩ := read a hn
  obtain ⟨inside, maps⟩ := ball a ((le_max_left _ _).trans ha)
  refine ⟨clock, prefixRoom, fun x hx => ?_⟩
  have here : x ∈ p.component a :=
    (final a hn).1 (ScheduledPreparedEndpoint.sourceBall_mono (E := D) le a hx)
  have coordinates := suffix x here
  refine ⟨prefixRoom.1 (maps V mem hx), ?_, coordinates,
    fun _ _ h => p.composed_words (U := U) (V := V) g (inside hx) mem coordinates h⟩
  exact funext fun i => ((coordinates i).1 []).self_of_nhds

#print axioms composed_words
#print axioms retest_on_balls

end Hilbert16.CleanRoom.ScheduledPreparedRetention
