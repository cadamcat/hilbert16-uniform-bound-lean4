import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterQuotient
/-! # Formation of the normalized field for a fitted visible center -/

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


section

variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)
  (Z : L.result.Correction)


def Formed : Prop :=
    ∃ (a : Fin (Z.result.d+1)) (read : ScheduledPreparedState.Reading Z.result.slots Z.result.anchors
      (value Z.result.slots (scheduledQuotient Z.result a L.pair.width p))),
      (read.next.fields read.slot).Positive ∧ Nonempty (OrdinaryPacketLimit (read.next.fields read.slot)) ∧
      ∀ᶠ x in Z.result.sourceFilter, value Z.result.slots (scheduledQuotient Z.result a L.pair.width p)
        =ᶠ[𝓝 x] fun y => (Y i).value (R.paired.project (L.physical y)) /
          monomialValue L.result.field L.pair.width y ^ p

theorem form_of_bound (formation : ScheduledPreparedFormationOn source) (uncut : H.endpoint.NoCut)
    (tick : X.clock = R.position.index ∘ s) (form : ScheduledRatio r)
    (high : 1 < p) (large : p < target)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    {K : ℝ} (hK : 1 ≤ K)
    (lower : ∀ᶠ x in L.result.sourceFilter, ∀ j < p-1,
      |ambientJet (List.replicate j (Fin.castAdd k (Fin.last n))) (Y i).value
        (R.mark.input (L.pair.input x))| ≤ K * monomialValue L.result.field L.pair.width x ^ (p-j)) :
    Formed (R := R) L Z := by
  obtain ⟨M, hM, bound⟩ := real_bound (R := R) L uncut tick form high large an coeff top
    (zero_lt_one.trans_le hK) lower
  exact corrected_quotient (R := R) L Z formation hM bound

end

namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c) (O : U.Opening)
  (J : ScheduledCalibratedInput O.retest.result (O.retest.paired.slot (R.paired.slot V.widthSlot))
    (raiseExponent O.retest.paired.node (scheduledWidthExponent U.node ν l)) (fun x => c + x O.axis))
  (ok : E.NoCut) {order target : ℕ} (L : (U.independent O J ok).Lift order target)
  (Z : L.result.Correction)

set_option maxHeartbeats 800000 in
/-- The selected quotient is positive by the uniform real bound.
Its ordinary limit is attached to the very reading whose germ
is the original scalar divided by the current width to order p.
Source: `05-elimination.tex:737–767,777–802`. -/
theorem normalized (formation : ScheduledPreparedFormationOn source) (uncut : H.endpoint.NoCut)
    (high : 1 < p) (large : p < target) (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    {v : ℝ} (unit : Tendsto (fun x => R.centerSum x / preparedCenterRoot E.field ν l x ^ (2*l))
      E.sourceFilter (𝓝 v)) :
    Formed (R := R) L Z := by
  obtain ⟨K, hK, lower⟩ := U.derivative_bounds O J ok L formation (by omega) multiple hl unit
  exact form_of_bound (R := R) L Z formation uncut (U.independent O J ok).aligned
    J.form high large an coeff top hK lower

end Fit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
