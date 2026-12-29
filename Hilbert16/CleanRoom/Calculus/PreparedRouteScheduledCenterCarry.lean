import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMarkCompletion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenExtension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMarkExposure
/-! # The cost of a parent equation after an independent lift -/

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


namespace Independent.Realized


variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)


open private before_uncut from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHit

theorem ambient_power (β : Space m) (a : ℕ) :
    monomialValue C.center.ambient.endpoint.field β (J.physicalMap (J.correction.result.anchors.point a)) =
      monomialValue H.endpoint.field β (B.point (J.atInput a)) := by
  let x := J.physicalMap (J.correction.result.anchors.point a)
  have room : x ∈ C.center.ambient.endpoint.field.core.realDomain := by
    change R.paired.project (J.replay.physical (J.correction.result.anchors.point a)) ∈ _
    rw [(J.points a).1]
    exact V.ambient.endpoint.anchors.admissible _
  have actual : x = B.point (J.atInput a) := J.atInput_point a
  change monomialValue C.center.ambient.endpoint.field β x = monomialValue (Y 0) β _
  rw [← actual]
  exact congrArg (fun z : Space m => Real.exp (-(∑ j, β j * z j))) (funext (C.before_scale x room))

set_option maxHeartbeats 1000000 in
/-- Keep the earlier equation on the full product until the
correction of the new physical hit. The old power is compared
at that hit, even if it is smaller than the center width.
Source: `05-elimination.tex:233–269,387–400,436–461,784–816`. -/
theorem parent_mark (formation : ScheduledPreparedFormationOn source) (uncut : H.endpoint.NoCut)
    (M : Mark V' H.endpoint) {β : Space m} (paid : M.Paid β)
    {σ : ℕ → ℝ} {a b : ℕ}
    (left : ∀ᶠ j in atTop, σ j ^ a ≤ monomialValue H.endpoint.field β (B.point (J.atInput j)))
    (right : ∀ᶠ j in atTop, σ j ^ b ≤ J.value j) :
    ∃ (Q : Mark V' J.correction.result) (δ : Space J.correction.result.m) (K : ℕ), Q.Paid δ ∧
      (∀ᶠ j in atTop, σ j ^ K ≤ monomialValue J.correction.result.field δ (J.correction.result.anchors.point j)) ∧
      ∀ᶠ x in J.correction.result.sourceFilter, Q.input =ᶠ[𝓝 x] M.input ∘ J.physicalMap := by
  obtain ⟨P, eq, price⟩ := M.advance (C.before_extension (β := β)) paid (γ := β) HEq.rfl
  have one := Passage.retested (V := V') (β := β) formation (before_uncut (C := C) uncut)
    R.history R.readings
  have two := Passage.prepare (V := V') (Z := U.change) (β := extendScaleCoefficient R.paired.node β)
    U.old U.chronological U.prepared
  have earlier : ∀ᶠ j in atTop, σ j ^ a ≤ monomialValue C.center.ambient.endpoint.field β
      (J.physicalMap (J.correction.result.anchors.point j)) :=
    left.mono fun j h => h.trans_eq (J.ambient_power β j).symm
  have later : ∀ᶠ j in atTop, σ j ^ b ≤ monomialValue J.replay.result.field J.replay.pair.width
      (J.correction.result.anchors.point j) := right.mono fun j h => h.trans_eq (J.read j)
  obtain ⟨Q, δ, K, cost, bound, read⟩ := (one.trans two).complete P price J.replay J.correction
    (ρ := σ) earlier later
  rw [eq] at read
  exact ⟨Q, δ, K, cost, bound, read⟩

end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
