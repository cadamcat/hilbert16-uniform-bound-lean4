import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMonomialLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitLoss
/-! # The regular divisor unit on the receiving graph -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {γ β : Space D.m}

theorem scheduled_monomial_map (M : RealPacketMap D.field E.field) (γ : Space D.m)
    (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
    monomialValue E.field (extendScaleCoefficient M.oldNode γ) x =
      monomialValue D.field γ (M.map x) := by
  simp only [monomialValue, extendScaleCoefficient_sum]
  exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
    congrArg (γ j * ·) (M.current_scale x hx j))

theorem scheduled_extended_strict {m M : ℕ} (e : Fin m ↪o Fin M) {β : Space m}
    (strict : 0 < exponentOfCoordinates m β) :
    0 < exponentOfCoordinates M (extendScaleCoefficient e β) := by
  have raised := raiseExponent_strictMono e strict
  change raiseExponentAdd e 0 < raiseExponent e (exponentOfCoordinates m β) at raised
  rw [map_zero, raiseExponent, exponentCoordinates_ofCoordinates] at raised
  exact raised

/-- Store the quotient of the Taylor polynomial and the current
divisor after imposing the transverse graph. A strict half power
certifies that the two ordinary germs of the quotient equal one.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:264–317,436–443`. -/
theorem ScheduledPreparedFormationOn.store_taylor_unit (formation : ScheduledPreparedFormationOn source)
    (M : RealPacketMap D.field E.field) (inputs : Tendsto M.map E.sourceFilter D.sourceFilter)
    (old : D.NoCut) (uncut : E.NoCut) (moderate : D.SourceModerate γ β)
    (strict : 0 < exponentOfCoordinates D.m β) (slot : Fin (D.n + D.k))
    {C : ℝ} (size : ∀ᶠ x in E.sourceFilter, |M.map x slot| ≤ C * monomialValue D.field β (M.map x))
    {depth : ℕ} (hd : 0 < depth) (i : Fin (E.d + 1))
    (stored : ∀ x ∈ E.field.core.realDomain, (E.slots i).value x =
      reverseTaylor slot depth (monomialValue D.field γ) (M.map x)) :
    let f : PacketFormula (E.d + 1) E.n E.m E.k :=
      .mul (.base i) (.monomial (-(extendScaleCoefficient M.oldNode γ)))
    ∃ (_valid : Stage.wellFormed E.slots E.anchors f)
      (read : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
      (_positive : (read.next.fields read.slot).Positive),
      (∀ side, ((read.next.fields read.slot).core.tree.array side).coeff 0 =
        realCoefficientGerm (fun _ : Space E.n => (1 : ℝ)) analyticAt_const) ∧
      ∀ x ∈ E.field.core.realDomain, value E.slots f x =
        reverseTaylor slot depth (monomialValue D.field γ) (M.map x) / monomialValue D.field γ (M.map x) := by
  intro f
  have valid : Stage.wellFormed E.slots E.anchors f := ⟨trivial, trivial⟩
  have exactUnit (x : Space (E.n + E.k)) (hx : x ∈ E.field.core.realDomain) :
      value E.slots f x =
        reverseTaylor slot depth (monomialValue D.field γ) (M.map x) / monomialValue D.field γ (M.map x) := by
    change (E.slots i).value x * Factors.exponential (-(extendScaleCoefficient M.oldNode γ)) (E.field.scale x) = _
    rw [Factors.exponential_neg, ← div_eq_mul_inv, stored x hx]
    exact congrArg (_ / ·) (scheduled_monomial_map (D := D) (E := E) M γ x hx)
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start E.chain) f valid
  have limit := moderate.taylor_unit old strict inputs slot size hd
  have bound := ScheduledPreparedEndpoint.bounded_of_tendsto (D := E)
    (limit.congr' (uncut.source_inside.mono fun x hx => (exactUnit x hx).symm))
  let positive := read.positive_of_bound bound
  let δ := extendScaleCoefficient M.oldNode (halfExponent β)
  have reduced := moderate.taylor_unit_half old strict inputs slot size hd
  have error : BoundedNear E.anchors.point E.b (fun x => (value E.slots f x - 1) / monomialValue E.field δ x) := by
    apply ScheduledPreparedEndpoint.bounded_of_tendsto (D := E) (c := 0)
    refine reduced.congr' ?_
    filter_upwards [uncut.source_inside] with x hx
    rw [exactUnit x hx, scheduled_monomial_map (D := D) (E := E) M (halfExponent β) x hx]
  exact ⟨valid, read, positive, formation.germ_of_strict_error E δ
    (scheduled_extended_strict _ (halfExponent_pos strict)) read positive
    (g := fun _ => 1) analyticAt_const error, exactUnit⟩

end Hilbert16.CleanRoom.Route
