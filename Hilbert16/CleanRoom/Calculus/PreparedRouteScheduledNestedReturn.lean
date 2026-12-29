import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTrace
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVariation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterProduct
/-! # Returning to the physical arguments of the earlier solve -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


namespace Terminal.Parent.Location.Trace

variable {T₀ : Terminal V} {Q : V'.Past H.endpoint} {β : Space m} {S : T₀.Parent Q β}
    {D : S.terminal.Supply} {I : S.terminal.Occurrence D} {K : T₀.Occurrence (S.lower D)}
    {R} {L : S.Location I K} {J : Records K R}
    {ρ : ℕ → ℝ} {U : R.Independent ρ} {q N t order : ℕ}
    {Y₁ : Rows V q} {X : ScheduledParameterRows E q J.ξ}
    (Z : L.Trace J) (G : U.Paired Z.prior) (A₁ : U.Realized (R.parameterSquare Y₁ X) N order t)

open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

def completed := G.prior.corrected A₁.replay A₁.correction

theorem physical_germ :
    ∀ᶠ x in A₁.correction.result.sourceFilter,
      (Z.completed G A₁).input =ᶠ[𝓝 x] Q.mark.input ∘ A₁.physicalMap := by
  have move := (U.argument.maps.tendsto_source U.argument.strict).comp
    (A₁.replay.corrected_inputs A₁.correction)
  have smooth := (ScheduledComparedLift.Coordinates.tangent_eq (R := A₁.replay))
  have before : Tendsto id A₁.correction.result.sourceFilter A₁.replay.result.sourceFilter :=
    ScheduledComparedLift.before A₁.correction A₁.replay.pair.uncut
  filter_upwards [Independent.corrected_previous G A₁.replay A₁.correction,
    move.eventually Z.physical, before.eventually smooth] with x first second on
  exact first.trans (on.1.continuousAt.eventually second)

/-- Select only after the actual earlier physical hit is known.
Every previous record is still read by its original map, evaluated
on the completed independent arguments.
Source: `05-elimination.tex:636–658,884–898,984–1016`. -/
structure Return where
  s : ℕ → ℕ
  strict : StrictMono s
  hits : ∀ a, (Z.completed G A₁).input (A₁.correction.result.anchors.point (s a)) =
    V'.line.center (Q.clock (A₁.atInput (s a)))

theorem select_return : Nonempty (Z.Return G A₁) := by
  have hit := (A₁.correction.result.near_self.tendsto_source strictMono_id).eventually
    (Z.physical_germ G A₁)
  obtain ⟨j, hj⟩ := eventually_atTop.mp hit
  refine ⟨⟨fun a => a+j, fun _ _ h => Nat.add_lt_add_right h j, fun a => ?_⟩⟩
  exact (hj _ (Nat.le_add_left j a)).self_of_nhds.trans
    ((congrArg Q.mark.input (A₁.atInput_point _)).trans (Q.center _))

namespace Return

variable {Z G A₁} (W : Z.Return G A₁)

abbrev result := A₁.correction.result.selectAnchors W.s W.strict

theorem moves : Tendsto id W.result.sourceFilter A₁.correction.result.sourceFilter :=
  (selected_moves _ A₁.uncut _ W.strict).2

theorem uncut : W.result.NoCut := (selected_moves _ A₁.uncut _ W.strict).1

theorem graph : W.result.GraphRecipe :=
  A₁.correction.result.chain.graphRecipe_subsequence W.s W.strict A₁.graph

def past : V'.Past W.result := by
  let M := Z.completed G A₁
  let j : ScheduledPreparedPosition source (W.result.n+W.result.k) :=
    ⟨M.position.before, M.position.instruction, M.position.input, M.position.index ∘ W.s,
      M.position.strict.comp W.strict⟩
  have mem : j ∈ W.result.path :=
    List.mem_append_left _ (List.mem_map.mpr ⟨M.position, M.member, rfl⟩)
  have idx : A₁.correction.result.chain.index = H.index ∘ A₁.atInput := by
    rw [A₁.clock, R.indices, V.ambient_index, V.lower_clock, Independent.Realized.atInput, V.clock]
    rfl
  have previous : H.index = V'.ambient.index ∘ Q.clock := Q.indices
  exact ⟨j, mem, M.paired, Q.clock ∘ A₁.atInput ∘ W.s, Q.strict.comp (A₁.atInput_strict.comp W.strict),
    congrArg (· ∘ W.s) (idx.trans (congrArg (· ∘ A₁.atInput) previous)), W.hits,
    M.readings, M.transverse, M.solved, M.passive, M.history⟩

def clock := A₁.selected ∘ W.s

theorem grows : StrictMono W.clock := A₁.strict.comp W.strict

theorem read : ∀ᶠ x in W.result.sourceFilter, W.past.mark.input =ᶠ[𝓝 x] Q.mark.input ∘ A₁.physicalMap :=
  W.moves.eventually (Z.physical_germ G A₁)

end Return

end Terminal.Parent.Location.Trace

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
