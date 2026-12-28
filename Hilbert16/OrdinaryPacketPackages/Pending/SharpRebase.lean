import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Sharp.Availability
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Differentiated
import Hilbert16.Retest.FormalArray
/-! # Same-path rebase of the sharp core -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}

/-- The sharpened selected family: the same family, histories, request and tests, with the
sharpened evaluations and differentiated bounds. -/
def sharpRebaseFamily
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) :
    SelectedHistoryFamily (sharpAvailability (t₀ := t₀) (e := e) V) rateConstant R where
  family := S.family
  evaluation q := sharpEvaluation (S.evaluation q)
  bounds := sharpDifferentiatedBounds S.bounds
  history := S.history
  request := S.request
  tests := by
    intro q
    simpa [sharpAvailability, sharpState] using S.tests q
  lifts := by
    intro q
    simpa [sharpAvailability, sharpState, sharpEvaluation] using S.lifts q
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

/-- A certified source family yields a certified sharpened family. -/
theorem sharpRebaseFamily_certified
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V U.rateConstant R)
    (hS : U.certified R S) :
    U.TransportCertificate (V' := sharpAvailability (t₀ := t₀) (e := e) V)
      id U.rateConstant U.growthBound R (sharpRebaseFamily (t₀ := t₀) (e := e) S) := by
  unfold UniformForwardAnchorProduction.TransportCertificate
  refine ⟨⟨R, S, ?_, hS⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro q
      rfl
    · intro e he
      exact ⟨e, he, rfl⟩
    · intro e he
      exact ⟨e, he, rfl⟩
  · intro L hL
    exact sharpLabelGrowth (U.certified_growth R S hS L hL)

/-- Exactness is kept by the sharpened family. -/
theorem sharpRebaseFamily_exact
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) (hS : S.Exact) :
    (sharpRebaseFamily (t₀ := t₀) (e := e) S).Exact := by
  intro q
  obtain ⟨B, hB⟩ := hS q
  refine ⟨sharpDifferentiatedBounds B, ?_⟩
  change sharpState (V.state (S.history q)) = _
  rw [hB]
  rfl

/-- The label growth of a sharpened family is the growth of the source family. -/
theorem sharpRebaseFamily_growthAt
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R R₀ : PacketRequest m n k b}
    {growthBound : PacketRequest m n k b → ℝ}
    (S : SelectedHistoryFamily V rateConstant R) (h : S.GrowthAt R₀ growthBound) :
    (sharpRebaseFamily (t₀ := t₀) (e := e) S).GrowthAt R₀ growthBound := by
  intro L hL
  exact ⟨sharpLabelGrowth (h L hL).1, fun q => sharpLabelGrowth ((h L hL).2 q)⟩

/-- An ordinary room fit of the core is an ordinary room fit of the sharp core. -/
theorem sharpRebaseRoomFits {R R' : PacketRequest m n k b}
    (h : OrdinaryRoomFits C R R') : OrdinaryRoomFits (sharpCore C t₀ e) R R' := by
  refine ⟨?_, h.2⟩
  intro sign α hterminal hnew
  have hnewBase : PacketRequest.NewLabel C R R' sign α := by
    simpa [PacketRequest.NewLabel, sharpCore] using hnew
  exact h.1 sign α hterminal hnewBase

/-- The same-path rebase clause of the sharp core.
Source: 03-separation.tex:91–98,106–112,1211–1287,1335–1354; 04-calculus.tex:46–77. -/
theorem sharp_rebase {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    CertifiedRebaseClause (sharpAvailability (t₀ := t₀) (e := e) V) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := sharpAvailability (t₀ := t₀) (e := e) V) id U.rateConstant
        U.growthBound) := by
  intro R S' hcert R' hLater held hsmall hFit background
  rcases hcert.1 with ⟨R₀, S, hImage, hUS⟩
  rcases hImage with ⟨hbase, hthreshold₁, hthreshold₂⟩
  have hhistory : ∀ q, S'.history q = S.history q := by
    intro q
    change id (S'.history q) = S.history q
    exact hbase q
  have hrequest : R₀ = R := by
    calc
      R₀ = (V.state (S.history 0)).request := (S.request 0).symm
      _ = (V.state (S'.history 0)).request := by rw [hhistory 0]
      _ = R := by
        exact S'.request 0
  subst R₀
  have hstateTests (q : ℕ) :
      HEq ((V.state (S.history q)).family.test ()) (S'.family.test q) := by
    have h : HEq ((V.state (S'.history q)).family.test ()) (S'.family.test q) := by
      simpa [sharpAvailability, sharpState] using S'.tests q
    rw [hhistory q] at h
    exact h
  have htests : ∀ q, S.family.test q = S'.family.test q := by
    intro q
    apply eq_of_heq
    exact (S.tests q).symm.trans (hstateTests q)
  have hlifts : ∀ q, (S.evaluation q).lift = (S'.evaluation q).lift := by
    intro q
    have hstateLift : ((V.state (S.history q)).evaluation ()).lift =
        (S'.evaluation q).lift := by
      have h : ((V.state (S'.history q)).evaluation ()).lift =
          (S'.evaluation q).lift := by
        simpa [sharpAvailability, sharpState, sharpEvaluation] using S'.lifts q
      rw [hhistory q] at h
      exact h
    exact (S.lifts q).symm.trans hstateLift
  have hsmallBase : ∀ q sign (j : Fin m) z,
      z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger := by
    intro q sign j z hz
    rw [htests q] at hz ⊢
    exact hsmall q sign j z hz
  have hFitBase : OrdinaryRoomFits C (R.withRoom R'.ordinary) R' := by
    refine ⟨?_, hFit.2⟩
    intro sign α hterminal hnew
    have hnewBase : PacketRequest.NewLabel C (R.withRoom R'.ordinary) R' sign α := by
      simpa [PacketRequest.NewLabel, sharpCore, PacketRequest.withRoom] using hnew
    exact hFit.1 sign α hterminal hnewBase
  rcases U.forward_families.rebase R S hUS R' hLater held hsmallBase hFitBase background with
    ⟨R'', hRefines, hLater'', hOrd'', hJoins, hCollar, minShift, hMinShift, hBackstep,
      hContinue⟩
  refine ⟨R'', hRefines, hLater'', sharpRebaseRoomFits hOrd'', hJoins, hCollar, minShift,
    hMinShift, hBackstep, ?_⟩
  intro shift hshift
  rcases hContinue shift hshift with
    ⟨S₀, hExact, hStartFloor, hSuccessor, hExpressions, hClock, hPhase, hCertified, hGrowth⟩
  refine ⟨sharpRebaseFamily S₀, sharpRebaseFamily_exact S₀ hExact, ?_, ?_, ?_, hClock, hPhase,
    sharpRebaseFamily_certified U S₀ hCertified, sharpRebaseFamily_growthAt S₀ hGrowth⟩
  · simpa only [SelectedHistoryFamily.StartFloor, sharpRebaseFamily] using hStartFloor
  · intro q
    rcases hSuccessor q with ⟨hpath, hanchor, hlift, hjoins⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [SamePacketPath, sharpRebaseFamily, htests q] using hpath
    · simpa [sharpRebaseFamily, htests q] using hanchor
    · simpa [sharpRebaseFamily, sharpEvaluation, hlifts q] using hlift
    · intro sign j hj
      have hjoin := hjoins sign j hj
      rw [htests q] at hjoin
      exact hjoin
  · intro ex hex
    obtain ⟨ex₀, hex₀, heq₀⟩ := hthreshold₂ ex hex
    obtain ⟨ex₁, hex₁, heq₁⟩ := hExpressions ex₀ hex₀
    exact ⟨ex₁, hex₁, heq₀.trans heq₁⟩

end Hilbert16.OrdinaryPacketPackages
