import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPairedStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Leading terms on independently chosen positive restrictions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}
  {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

/-- At the two computed slots the comparison includes formal vanishing
and the two leading germs, also when the first exponent is positive. -/
structure ReadComparison (p : ScheduledPreparedRetention E D)
    (X : RealPacketField E.Tag E.F E.n E.b) (Y : RealPacketField D.Tag D.F D.n D.b) : Prop where
  positive : Y.Positive
  limits : ∀ side, (Y.core.tree.array side).coeff 0 =
    p.coefficientPullback ((X.core.tree.array side).coeff 0)
  vanishing : Y.core.tree.array.IsZero ↔ X.core.tree.array.IsZero
  first : ∀ ν : FlagExponent E.m, FirstPairedExponent X.core ν →
    FirstPairedExponent Y.core (raiseExponent p.node ν) ∧
      ∀ side, (Y.core.tree.array side).coeff (raiseExponent p.node ν) =
        p.coefficientPullback ((X.core.tree.array side).coeff ν)

private theorem paired_indices (strict : StrictMono sub) (u v : ℕ) :
    ∃ (s t : ℕ → ℕ), StrictMono s ∧ StrictMono t ∧
      ∀ a, sub (t a + v) = s a + u := by
  let t := fun a : ℕ => a + u
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have ge (a : ℕ) : u ≤ sub (t a + v) :=
    le_trans ((Nat.le_add_left _ a).trans (Nat.le_add_right _ _)) (strict.id_le _)
  refine ⟨fun a => sub (t a + v) - u, t, ?_, ht, fun a => (Nat.sub_add_cancel (ge a)).symm⟩
  intro a b hab
  have lt := strict (Nat.add_lt_add_right (ht hab) v)
  have := ge a
  dsimp only
  omega

private theorem comparison_of_paired_reads
    (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (ok : Stage.wellFormed E.slots E.anchors f)
    (U : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (W : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (p.raise f)))
    (pos : (U.next.fields U.slot).Positive) (same : p.SameStage U.storedMap.subsequence compare) :
    p.ReadComparison (U.next.fields U.slot) (W.next.fields W.slot) := by
  obtain ⟨pos', limits⟩ := same.normalized_coefficients f _ rfl U W pos
  have ok' := same.admissible f ok
  have paired := p.afterPairedStores_sameStage_zero f ok U pos ok' W pos' (s := id) same
  have vanish := paired.array_zero_iff (Fin.last (E.d + 1))
  have first := paired.leading formation (Fin.last (E.d + 1))
  change (W.stored (Retention.appendSlots p.slot (Fin.last (E.d + 1)))).core.tree.array.IsZero ↔
    (U.stored (Fin.last (E.d + 1))).core.tree.array.IsZero at vanish
  rw [Retention.appendSlots_last, W.stored_last, U.stored_last] at vanish
  refine ⟨pos', limits, vanish, ?_⟩
  change ∀ ν : FlagExponent E.m, FirstPairedExponent (U.stored (Fin.last (E.d + 1))).core ν →
    FirstPairedExponent (W.stored (Retention.appendSlots p.slot (Fin.last (E.d + 1)))).core
      (raiseExponent p.node ν) ∧ ∀ side,
    ((W.stored (Retention.appendSlots p.slot (Fin.last (E.d + 1)))).core.tree.array side).coeff
      (raiseExponent p.node ν) = p.coefficientPullback
        (((U.stored (Fin.last (E.d + 1))).core.tree.array side).coeff ν) at first
  rwa [Retention.appendSlots_last, W.stored_last, U.stored_last] at first

/-- Two positive stores need not skip the same initial segment.
Restrict both input histories to matching tails, reusing the actual
fields of each read. The leading comparison then holds for those
original fields, independently of the temporary selections.
Source: `04-calculus.tex:197–209,223–241,561–586,1121–1133`. -/
theorem SameStage.read_leading (same : p.SameStage sub compare)
    (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (g : PacketFormula (D.d + 1) D.n D.m D.k)
    (eq : p.raise f = g) (ok : Stage.wellFormed E.slots E.anchors f)
    (U : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (W : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots g))
    (pos : (U.next.fields U.slot).Positive) :
    p.ReadComparison (U.next.fields U.slot) (W.next.fields W.slot) := by
  subst g
  obtain ⟨s, t, hs, ht, points⟩ := paired_indices same.strict U.next.skipped W.next.skipped
  have left := U.storedMap.strictMono.comp hs
  have right := W.storedMap.strictMono.comp ht
  let E' := E.selectAnchors _ left
  let D' := D.selectAnchors _ right
  let q := p.selectAnchors left right
  have stage : q.SameStage id compare :=
    p.sameStage_selectAnchors left right same strictMono_id (Eventually.of_forall points)
  let U' := U.selected (B := E'.anchors) hs rfl
  let W' := W.selected (B := D'.anchors) ht rfl
  have valid : Stage.wellFormed E'.slots E'.anchors f :=
    PacketFormula.Admissible.comp left.tendsto_atTop f ok
  have result := comparison_of_paired_reads (p := q) formation f valid U' W' pos stage
  exact ⟨result.positive, result.limits, result.vanishing, result.first⟩

#print axioms SameStage.read_leading

end Hilbert16.CleanRoom.ScheduledPreparedRetention
