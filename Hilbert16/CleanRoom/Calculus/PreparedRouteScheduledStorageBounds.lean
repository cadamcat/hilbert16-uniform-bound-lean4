import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPowerLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoragePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoredFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Operand comparisons preserved by a simultaneous store -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledStoragePair

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {R : ScheduledReplayPair D E}
  {f : PacketFormula (D.d + 1) D.n D.m D.k} (S : ScheduledStoragePair R f)
  {j a loss budget : ℕ} {B : ℕ → ℕ} {names : Set (Space D.m)}

private theorem previous (g : PacketFormula (E.d + 1) E.n E.m E.k)
    {h h' : Space (D.n + D.k) → ℝ}
    (same : EqOn h' h S.old.field.core.realDomain)
    (bounds : E.Compares R.width j a (value E.slots g) (h ∘ R.input) ∧
      E.Grows R.width j loss (h ∘ R.input)) :
    S.result.Compares R.width j a (value S.result.slots (g.map Fin.castSucc id id id)) (h' ∘ R.input) ∧
    S.result.Grows R.width j loss (h' ∘ R.input) := by
  have eq : ∀ᶠ x in S.result.sourceFilter,
      (h ∘ R.input) =ᶠ[𝓝 x] (h' ∘ R.input) := by
    have old := (S.maps.tendsto_source (S.strict.comp S.out.storedMap.strictMono)).eventually
      S.center.source_inside
    filter_upwards [old] with x hx
    filter_upwards [(S.old.field.core.realDomain_open.preimage R.input.continuous).mem_nhds hx] with y hy
    exact (same hy).symm
  have valueEq : ∀ᶠ x in S.result.sourceFilter,
      value E.slots g =ᶠ[𝓝 x] value S.result.slots (g.map Fin.castSucc id id id) := by
    filter_upwards [S.uncut.source_inside] with x hx
    filter_upwards [S.result.field.core.realDomain_open.mem_nhds hx] with y hy
    exact (S.out.replayed_formula_value g hy).symm
  exact ⟨ScheduledPreparedChain.transfer_comparison (H := E.chain) (J := S.result.chain)
      S.sends S.out.storedMap.strictMono S.uncut R.positive S.width (valueEq.and eq) bounds.1,
    ScheduledPreparedChain.transfer_growth (H := E.chain) (J := S.result.chain)
      S.sends S.out.storedMap.strictMono S.uncut R.positive S.width eq bounds.2⟩

private theorem current (close : E.Compares R.width j a (value E.slots (R.lift f))
    (value D.slots f ∘ R.input)) :
    let i := Fin.last (E.d + 1)
    let g := (S.old.slots (Fin.last (D.d + 1))).value ∘ R.input
    S.result.Compares R.width j a (S.result.slots i).value g ∧
    S.result.Grows R.width j loss g := by
  intro i g
  have cmp : S.result.Compares R.width j a (S.result.slots i).value g := by
    refine ScheduledPreparedChain.transfer_comparison (H := E.chain) (J := S.result.chain)
      S.sends S.out.storedMap.strictMono S.uncut R.positive S.width ?_ close
    have old := (S.maps.tendsto_source (S.strict.comp S.out.storedMap.strictMono)).eventually
      S.center.source_inside
    filter_upwards [S.uncut.source_inside, old] with x hx hx'
    constructor
    · filter_upwards [S.result.field.core.realDomain_open.mem_nhds hx] with y hy
      exact (S.out.stored_result_value hy).symm
    · filter_upwards [(S.old.field.core.realDomain_open.preimage R.input.continuous).mem_nhds hx'] with y hy
      exact (S.read.stored_result_value hy).symm
  refine ⟨cmp, ?_⟩
  intro u z p near hu power
  have small := (S.uncut.monomial_zero R.positive).comp (near.tendsto_source hu)
  have unit : ∀ᶠ l in atTop, 0 < (monomialValue S.result.field R.width ∘ z) l ∧
      (monomialValue S.result.field R.width ∘ z) l ≤ 1 :=
    (small.eventually (ge_mem_nhds one_pos)).mono fun _ h => ⟨Real.exp_pos _, h⟩
  have grow := near.slot_growth hu S.uncut R.positive power i j
  exact (cmp near hu power).symm.growIn (grow.of_le le_rfl (Nat.zero_le loss) unit)
    (unit.mono fun _ h => ⟨h.1.le, h.2⟩)

/-- The positive new slot again has zero forward loss. Every
previous operand remains available, including reciprocal formulas
that were never separate positive slots.
Source: `05-elimination.tex:264–281,307–332,439–489`. -/
theorem operands (ops : R.Operands B budget names)
    (close : E.Compares R.width budget (budget + 2) (value E.slots (R.lift f)) (value D.slots f ∘ R.input)) :
    S.after.Operands B budget names := by
  refine ⟨?_, fun γ hγ => S.out.replayed_formula_wellFormed _ (ops.2.1 γ hγ), ?_⟩
  · intro i
    change Fin (D.d + 1 + 1) at i
    induction i using Fin.lastCases with
    | last => rw [S.last_slot]; exact trivial
    | cast i =>
      rw [S.previous_slot]
      exact S.out.replayed_formula_wellFormed _ (ops.1 i)
  · intro j a le
    have old := ops.2.2 j a le
    constructor
    · intro i
      change Fin (D.d + 1 + 1) at i
      induction i using Fin.lastCases with
      | last =>
        rw [S.last_slot]
        exact S.current (j := j) (a := a) (loss := B j) (close.of_le R.uncut R.positive (by omega) (by omega))
      | cast i =>
        rw [S.previous_slot]
        exact S.previous _ (S.read.stored_old_value i) (old.1 i)
    · intro γ hγ
      have same : EqOn (monomialValue S.old.field γ) (monomialValue D.field γ) S.old.field.core.realDomain := by
        intro x hx
        have eq : S.old.field.scale x = D.field.scale x :=
          funext fun i => S.read.storedMap.current_scale x hx i
        exact congrArg (fun z : Space D.m => Real.exp (-(∑ j, γ j * z j))) eq
      exact S.previous _ same (old.2 γ hγ)

#print axioms operands

end Hilbert16.CleanRoom.Route.ScheduledStoragePair
