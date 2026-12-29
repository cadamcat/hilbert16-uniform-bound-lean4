import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedAccurate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedCost
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordWeakening
/-! # The simultaneous field, inverse and record estimates at a pending center -/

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

namespace Return

variable {Z G A₁} (W : Z.Return G A₁)


include W in
set_option maxHeartbeats 2400000 in
/-- Each power in the inverse price depends only on the two
earlier prices and the order of the field tolerance. The extra
precision for the record can be chosen afterwards.
Source: `05-elimination.tex:636–673,870–898,936–968,984–1016`. -/
theorem answer (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (old : H.endpoint.NoCut) (ok : E.NoCut)
    (degree : n+1 ≤ n') (size : n+1+k = n'+k') (lower : E.n ≤ n+1) (total : E.n+E.k = n+k+1)
    (one : U.input.n + U.input.k = R.position.before.n + R.position.before.k + 1)
    (front : U.Front) (standard : U.reference = R.target)
    (parameter : U.parameter ∉ range U.paired.position)
    (orderPos : 1 ≤ order)
    {q₀ N₀ c M a b₁ : ℕ} (Y₀ : Rows V' q₀) (ready : Q.Ready Y₀ (V'.width.value ∘ Q.clock) N₀)
    (low : ∀ᶠ j in atTop, V'.width.value (Q.clock j) ^ c ≤ monomialValue H.endpoint.field β (B.point j))
    (scale : U.Scaled J.ρ M)
    {μ : FlagExponent I.position.before.m}
    (flat : W.past.Flat (raiseExponent W.records.g.node μ) M)
    (bound : R.WithParameter Y₁ J.ξ J.ρ b₁)
    (depth : t = (a+p+1)+(2*(M+1))*(4*N+1)+b₁)
    (acc : J.Accurate ((a+p+1)+(2*(M+1))*(4*N+1)))
    (resp : R.Response Y₁ J.ξ (Pi.single (J.g.position K.parameter) 1) J.ρ
      ((a+p+1)+(2*(M+1))*(4*N+1))) (k₁ : ℕ) :
    Nonempty (Answer I μ M k₁ ((2*(M+1))*(4*N+1) + 2*N₀) a) := by
  have er := W.accurate (b₁ := (a+p+1)+(2*(M+1))*(4*N+1)) standard scale
    (by omega : 1 ≤ a+p+1) (by omega) (by omega) acc
  have der := W.response Y₀ laws.formation front ok old orderPos parameter scale bound depth resp
  have inv := W.inverse Y₀ laws.formation old scale parameter ready
  have norm := W.paid laws.formation scale low
  have count : W.result.n + W.result.k = E.n+E.k+1 := (A₁.degree one).1
  have le : W.result.n ≤ E.n+1 := (A₁.degree one).2
  obtain ⟨X₀, _⟩ := ready.2
  have active : q₀+k₀ = n+1+k := X₀.cardinal
  have initial : W.result.chain.initial = A₁.correction.result.chain.initial := rfl
  exact ⟨⟨W.result, W.past, W.records, W.graph, W.uncut, (A₁.retest_family all).of_initial initial,
    by omega, by omega, flat, norm, q₀, Y₀, by omega, inv, er.weaken (by omega),
    Response.weaken W.past der W.records.positive W.records.small (by omega), W.records.prefixes W.uncut k₁⟩⟩

end Return

end Terminal.Parent.Location.Trace

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
