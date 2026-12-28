import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoined
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The two auxiliary arguments in a calibrated thickness change -/

set_option autoImplicit false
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


namespace Mark

variable {D W : ScheduledPreparedEndpoint source} (M : Mark V E)

/-- The order of the two new arguments is immaterial. On
the independent product they read either the thickness variable
or the exposed transverse coordinate. Earlier inputs agree as
germs, so the identities also control their derivatives.
Source: `05-elimination.tex:233–269,345–378,636–673,870–898`. -/
structure Pair (M : Mark V E) (D : ScheduledPreparedEndpoint source)
    (f : Space (D.n+D.k) → Space (E.n+E.k))
    (u w : Space (D.n+D.k) → ℝ) (node : Fin E.m ↪o Fin D.m) where
  prior : Mark V D
  g : ScheduledPreparedRetention M.position.before prior.position.before
  history : ScheduledPreparedRetention.Iterated M.position.before g
  names : prior.paired = M.paired.comp g
  read : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x,
    g.project (prior.position.input y) = M.position.input (f y)
  extra : ∀ᶠ x in D.sourceFilter, ∀ i, i ∉ range g.position →
    (∀ᶠ y in 𝓝 x, prior.position.input y i = u y) ∨
    (∀ᶠ y in 𝓝 x, prior.position.input y i = w y)
  pay : ∀ β, M.Paid β → prior.Paid (extendScaleCoefficient node β)

namespace Adjoined

variable {M} {f : Space (D.n+D.k) → Space (E.n+E.k)}
    {h : Space (W.n+W.k) → Space (D.n+D.k)}
    {u : Space (D.n+D.k) → ℝ} {w : Space (W.n+W.k) → ℝ}
    {a : Fin E.m ↪o Fin D.m} {b : Fin D.m ↪o Fin W.m}
    (P : M.Adjoined D f u a) (Q : P.prior.Adjoined W h w b)

def pair (moves : Tendsto h W.sourceFilter D.sourceFilter)
    (cont : ∀ᶠ x in W.sourceFilter, ContinuousAt h x) :
    M.Pair W (f ∘ h) (u ∘ h) w (a.trans b) where
  prior := Q.prior
  g := P.g.comp Q.g
  history := P.history.trans Q.history
  names := by rw [Q.names, P.names]; rfl
  read := by
    filter_upwards [Q.read, cont, moves.eventually P.read] with x later smooth prev
    filter_upwards [later, smooth.eventually prev] with y on before
    exact (P.g.comp_project Q.g _).trans ((congrArg P.g.project on).trans before)
  extra := by
    filter_upwards [Q.read, Q.extra, cont, moves.eventually P.extra] with x later extra smooth prev i off
    by_cases kept : i ∈ range Q.g.position
    · obtain ⟨j, rfl⟩ := kept
      have outside : j ∉ range P.g.position := by
        rintro ⟨l, rfl⟩
        exact off ⟨l, P.g.comp_position Q.g l⟩
      left
      filter_upwards [later, smooth.eventually prev] with y on before
      have eq := congrFun on j
      rw [Q.g.project_eq] at eq
      exact eq.trans (before j outside)
    · exact Or.inr (extra.mono fun _ e => e _ kept)
  pay := by
    intro β old
    have price := Q.pay _ (P.pay _ old)
    erw [extendScaleCoefficient_comp a b (a.trans b) (fun _ => rfl) β]
    exact price

end Adjoined

variable {Z : E.Correction} {p : ScheduledPreparedRetention Z.result D}
    {s : ℕ → ℕ} {j : Fin (D.d+1)} {μ : FlagExponent D.m} {u : Space D.n → ℝ}
    (A₀ : ScheduledCalibratedInput D j μ u)

theorem prepare (old : E.NoCut) (graph : D.GraphRecipe)
    (whole : p.Chronological s (fun _ _ g => g.LeadingComparison))
    (one : D.n+D.k = E.n+E.k+1) {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range p.position) :
    Nonempty (M.Pair A₀.result (p.project ∘ A₀.openInput.input)
      (fun x => A₀.openInput.input x ξ) (fun x => x (Fin.castAdd A₀.result.k A₀.openInput.axis))
      (p.node.trans A₀.openInput.node)) := by
  obtain ⟨P⟩ := (M.atCorrection Z).adjoin whole (Z.uncut old) graph one fresh
  obtain ⟨Q⟩ := P.prior.expose A₀ (whole.noCut (Z.uncut old)) graph
  let L := P.pair Q (A₀.openInput.maps.tendsto_source A₀.openInput.strict)
    (A₀.openInput.smooth.mono fun _ h => h.continuousAt)
  refine ⟨⟨L.prior, L.g, L.history, L.names, L.read, L.extra, fun β paid => L.pay β ?_⟩⟩
  exact (show ChargedSince E (M.position.before.path.length+1) β from paid).plain (correction_plain Z)


end Mark

#print axioms Mark.Adjoined.pair
#print axioms Mark.prepare

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
