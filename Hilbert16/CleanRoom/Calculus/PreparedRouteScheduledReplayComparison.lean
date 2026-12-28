import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledArguments
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSubstitutionCost
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAdmissible
/-! # The finite comparison at a pair of reached positions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- The cost is fixed from the old expression before choosing
the receiving list, its new records, or its Taylor formulas.
The estimate applies to every selection of nearby inputs on it.
Source: `05-elimination.tex:264–281,307–332,439–489`. -/
theorem comparison (formation : ScheduledPreparedFormationOn source) (B : ℕ → ℕ)
    (f : PacketFormula (D.d + 1) D.n D.m D.k) (valid : Stage.wellFormed D.slots D.anchors f)
    (order target : ℕ) :
    ∃ budget loss : ℕ, ∀ {E : ScheduledPreparedEndpoint source} (R : ScheduledReplayPair D E),
      R.Operands B budget f.Monomials →
      E.Compares R.width order target (value E.slots (R.lift f)) (value D.slots f ∘ R.input) ∧
      E.Grows R.width order loss (value D.slots f ∘ R.input) := by
  obtain ⟨o, c, l, compare⟩ := f.substitute_cost B order
  refine ⟨o + (target + c), l, ?_⟩
  intro E R operands
  have both {s : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)} {p : ℕ}
      (near : E.NearSamples s z) (hs : StrictMono s) (power : 1 ≤ p) :
      let W := monomialValue E.field R.width ∘ z
      let cut := frozenSlice E.oldFree z
      NearIn z W p cut order target (fun _ => value E.slots (R.lift f))
          (fun _ => value D.slots f ∘ R.input) ∧
        GrowIn z W p cut order l (fun _ => value D.slots f ∘ R.input) := by
    intro W cut
    have small : Tendsto W atTop (𝓝 0) :=
      (R.uncut.monomial_zero R.positive).comp (near.tendsto_source hs)
    have unit : ∀ᶠ i in atTop, 0 < W i ∧ W i ≤ 1 :=
      (small.eventually (ge_mem_nhds one_pos)).mono fun _ h => ⟨Real.exp_pos _, h⟩
    have coords (j : ℕ) (i : Fin E.n) :
        GrowIn z W p cut j (B j) (fun _ x => x (Fin.castAdd E.k i)) := by
      have conv := tendsto_pi_nhds.mp (E.source_ordinary.comp (near.tendsto_source hs)) i
      exact GrowIn.of_le (GrowIn.coordinate (Fin.castAdd E.k i) conv
        (unit.mono fun _ h => ⟨h.1.le, h.2⟩)) le_rfl (Nat.zero_le _) unit
    have inside := formation.inside_selection R.center R.ordinary.injective R.free.injective
      R.strict R.maps near hs power small f valid
    have estimate := compare R.ordinary R.free R.slots R.powers z W p cut
      (fun i => (D.slots i).value ∘ R.input) (D.field.scale ∘ R.input)
      (fun i => (E.slots i).value) E.field.scale small unit coords inside
      (target + c) (Nat.le_add_left _ _) (operands.on_balls near hs power le_rfl)
    rw [Nat.add_sub_cancel] at estimate
    have eq := eval_select R.ordinary.injective R.free.injective (fun i => (D.slots i).value)
      D.field.scale f
    unfold input at estimate
    rw [eq] at estimate
    exact estimate
  constructor
  · intro s z p near hs power
    exact (both near hs power).1
  · intro s z p near hs power
    exact (both near hs power).2

#print axioms comparison

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
