import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterContinue
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalSelect
/-! # Conditioned inputs for a numerical continuation -/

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


variable {q : ℕ} (S : Rows V q) {N : ℕ} {ρ : ℕ → ℝ}

/-- The earlier physical observation remains a square on the full
set of active inputs. Its denominator bounds and inverse use the
same numerical scale. Source: `05-elimination.tex:627–658,784–816`. -/
def Ready (R : V.Past E) (S : Rows V q) (ρ : ℕ → ℝ) (N : ℕ) : Prop :=
  R.PaidIn ρ ∧ ∃ X : ScheduledActiveRows E q,
    (R.square S X.vary X.unit X.frozen).Conditioned ρ N

include R S in
theorem ready_condition (uncut : E.NoCut) (ready : R.Ready S ρ N) :
    R.ConditionedAt q ρ N := by
  obtain ⟨⟨β, K, cost, cap⟩, X, old⟩ := ready
  have pos := old.choose_spec.2.mono fun _ h => h.1
  exact ⟨(R.denominators_of_charges uncut cost).change pos cap, _,
    R.covers_square S X.vary X.unit X.frozen, old⟩

theorem starting (uncut : H.endpoint.NoCut) :
    ∃ (q : ℕ) (S : Rows V q) (Q : V.Past V.lower), Q.clock = id ∧
      ∀ σ : ℕ → ℝ, (∀ᶠ j in atTop, 0 < σ j) → Q.Ready S σ 0 := by
  obtain ⟨q, ⟨X⟩⟩ := ScheduledActiveRows.exists_rows V.lower
  obtain ⟨Q, eq, ready⟩ := initial_ready X uncut
  refine ⟨q, initialRows X, Q, eq, fun σ pos => ?_⟩
  exact ⟨(ready σ pos).1, X, (ready σ pos).2⟩

variable {D : ScheduledPreparedEndpoint source} {f : Space (D.n+D.k) → Space (E.n+E.k)}
  {s : ℕ → ℕ} {J : ℕ}

/-- After a physical change, take the common tail for the earlier
center occurrence and the actual hit. Both the inverse powers and
the denominator list refer to these same selected samples.
Source: `05-elimination.tex:383–400,436–461,784–816`. -/
theorem finish_active (ready : R.Ready S ρ N)
    (step : ScheduledPhysicalStep D E f s (ρ ∘ s) J)
    (idx : D.chain.index = E.chain.index ∘ s)
    (M : Mark V D) {γ : Space D.m} {K : ℕ} (cost : M.Paid γ)
    (pay : ∀ᶠ a in atTop, ρ (s a) ^ K ≤ monomialValue D.field γ (D.anchors.point a))
    (eq : ∀ᶠ x in D.sourceFilter, M.input =ᶠ[𝓝 x] R.mark.input ∘ f) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V.Past (D.selectAnchors t ht)),
      Q.clock = R.clock ∘ s ∘ t ∧ Q.mark.input = M.input ∧ Q.Ready S (ρ ∘ s ∘ t) (J+N) := by
  obtain ⟨_, X, old⟩ := ready
  have on := (D.near_self.tendsto_source strictMono_id).eventually eq
  have clock : D.chain.index = V.ambient.index ∘ (R.clock ∘ s) :=
    idx.trans (congrArg (· ∘ s) R.indices)
  have hits : ∀ᶠ a in atTop, M.input (D.anchors.point a) = V.line.center (R.clock (s a)) := by
    filter_upwards [on] with a h
    exact h.self_of_nhds.trans ((congrArg R.mark.input (step.point a)).trans (R.center _))
  obtain ⟨t, ht, Q, tick, len, read⟩ := M.finish (R.strict.comp step.strict) clock hits
  refine ⟨t, ht, Q, tick, read, ⟨γ, K, ?_, ht.tendsto_atTop.eventually pay⟩, ?_⟩
  · have all := (show ChargedSince D (M.position.before.path.length+1) γ from cost).plain
      (PlainExtension.select D.chain t ht)
    change ChargedSince (D.selectAnchors t ht) (Q.position.before.path.length+1) γ
    rw [len]
    exact all
  · have germ : ∀ᶠ a in atTop, Q.mark.input =ᶠ[𝓝 (D.anchors.point (t a))] R.mark.input ∘ f := by
      rw [read]
      exact ht.tendsto_atTop.eventually on
    have result := R.continue_square S X Q old (step.select t ht) (J := 1)
      (Eventually.of_forall fun _ => (pow_one _).le) germ
    rw [one_mul] at result
    exact result

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
