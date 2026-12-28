import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonCongr
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMovePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledOneMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTwoMaps
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Comparison under paired ordinary substitutions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledMovePair

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {l l' : ℕ} {c : Space l} {c' : Space l'} {M : Move D.b c} {N : Move E.b c'}

variable {R : ScheduledReplayPair D E} {used : Set (Space D.m)}
  {old : Move.ScheduledPreparedMove M D.slots D.anchors}
  {new : Move.ScheduledPreparedMove N E.slots E.anchors}
  (S : ScheduledMovePair R used old new)


theorem transfer {j a loss : ℕ}
    {fW : Space (E.n+E.k) → ℝ} {fU : Space (D.n+D.k) → ℝ}
    {gW : Space (l'+E.k) → ℝ} {gU : Space (l+D.k) → ℝ}
    (readW : ∀ x ∈ (E.chain.move N new).endpoint.field.core.realDomain, gW x = fW (N.input E.k x))
    (readU : ∀ x ∈ (D.chain.move M old).endpoint.field.core.realDomain, gU x = fU (M.input D.k x))
    (bound : E.Compares R.width j a fW (fU ∘ R.input) ∧ E.Grows R.width j loss (fU ∘ R.input)) :
    (E.chain.move N new).endpoint.Compares R.width j a gW (gU ∘ S.after.input) ∧
    (E.chain.move N new).endpoint.Grows R.width j loss (gU ∘ S.after.input) := by
  have maps := ScheduledMoves.maps new R.uncut R.width R.positive
  obtain ⟨cmp, growth⟩ := maps.exact_pull bound.1 bound.2
  have sameW : ∀ᶠ x in (E.chain.move N new).endpoint.sourceFilter, fW ∘ N.input E.k =ᶠ[𝓝 x] gW := by
    filter_upwards [S.after.uncut.source_inside] with x hx
    filter_upwards [(E.chain.move N new).endpoint.field.core.realDomain_open.mem_nhds hx] with y hy
    exact (readW y hy).symm
  have sameU : ∀ᶠ x in (E.chain.move N new).endpoint.sourceFilter,
      (fU ∘ R.input) ∘ N.input E.k =ᶠ[𝓝 x] gU ∘ S.after.input := by
    have on := (S.after.maps.tendsto_source S.after.strict).eventually S.after.center.source_inside
    filter_upwards [on] with x hx
    filter_upwards [((D.chain.move M old).endpoint.field.core.realDomain_open.preimage S.after.input.continuous).mem_nhds hx] with y hy
    exact (congrArg fU (S.commute y)).trans (readU _ hy).symm
  exact ⟨cmp.congr S.after.uncut R.positive (sameW.and sameU),
    growth.congr S.after.uncut R.positive sameU⟩

/-- Neither a power nor an order of accuracy is lost in an
ordinary substitution with exactly commuting argument maps.
Source: `05-elimination.tex:254–281,307–332,387–400`. -/
theorem operands (formation : ScheduledPreparedFormationOn source) {B : ℕ → ℕ} {requested : ℕ}
    (ops : R.Operands B requested used) : S.after.Operands B requested used := by
  refine ⟨fun _ => trivial, fun γ hγ => (S.power_pullback formation γ hγ (ops.2.1 γ hγ)).1, ?_⟩
  intro j a le
  constructor
  · intro i
    refine S.transfer (fW := (E.slots (S.names.slot i)).value) (fU := (D.slots i).value)
      (gW := (new.slots (S.names.slot i)).value) (gU := (old.slots i).value)
      (ScheduledMoves.slot_value new _) (ScheduledMoves.slot_value old _) ?_
    have prev := (ops.2.2 j a le).1 i
    rw [S.names.agrees i] at prev
    exact prev
  · intro γ hγ
    refine S.transfer (fW := PacketFormula.value E.slots (R.powers γ))
      (fU := monomialValue D.field γ)
      (gW := PacketFormula.value (E.chain.move N new).endpoint.slots (S.after.powers γ))
      (gU := monomialValue (D.chain.move M old).endpoint.field γ)
      (S.power_pullback formation γ hγ (ops.2.1 γ hγ)).2 ?_ ((ops.2.2 j a le).2 γ hγ)
    intro x hx
    have eq : (D.chain.move M old).endpoint.field.scale x = D.field.scale (M.input D.k x) :=
      funext fun l => (old.scalarMap 0).current_scale _ hx l
    exact congrArg (fun z : Space D.m => Real.exp (-(∑ l, γ l * z l))) eq

#print axioms transfer
#print axioms operands

end Hilbert16.CleanRoom.Route.ScheduledMovePair
