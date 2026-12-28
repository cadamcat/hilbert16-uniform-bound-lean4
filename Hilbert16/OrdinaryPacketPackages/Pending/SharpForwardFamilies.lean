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
import Hilbert16.OrdinaryPacketPackages.Pending.SharpRebase
import Hilbert16.OrdinaryPacketPackages.Sharp.Availability
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Differentiated
import Hilbert16.Retest.FormalArray
/-! # Forward family clauses of the sharp core -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {t₀ : Tag} {e : Fin (n + k)}

private def sharpSelectedHistoryFamily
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

private def unsharpRegime (A : PacketRegimeWitness (sharpCore C t₀ e)) :
    PacketRegimeWitness C where
  point := A.point
  admissible := A.admissible
  ordinary_converges := A.ordinary_converges
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale := A.flag_scale
  flag_background := A.flag_background

private theorem sharpSelectedHistoryFamily_certified
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V U.rateConstant R)
    (hS : U.certified R S) :
    U.TransportCertificate (V' := sharpAvailability (t₀ := t₀) (e := e) V)
      id U.rateConstant U.growthBound R (sharpSelectedHistoryFamily (t₀ := t₀) (e := e) S) := by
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

private theorem sharpSelectedHistoryFamily_exact
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) (hS : S.Exact) :
    (sharpSelectedHistoryFamily (t₀ := t₀) (e := e) S).Exact := by
  intro q
  obtain ⟨B, hB⟩ := hS q
  refine ⟨sharpDifferentiatedBounds B, ?_⟩
  change sharpState (V.state (S.history q)) = _
  rw [hB]
  rfl

/-- The growth of a sharpened family is the growth of the source family: the labels of the
evaluations are read through `sharpEvaluation`, which keeps the cutoff-free parts.
Source: 03-separation.tex:93–103,1211–1287. -/
private theorem sharpSelectedHistoryFamily_growthAt
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R R₀ : PacketRequest m n k b}
    {growthBound : PacketRequest m n k b → ℝ}
    (S : SelectedHistoryFamily V rateConstant R) (h : S.GrowthAt R₀ growthBound) :
    (sharpSelectedHistoryFamily (t₀ := t₀) (e := e) S).GrowthAt R₀ growthBound := by
  intro L hL
  exact ⟨sharpLabelGrowth (h L hL).1, fun q => sharpLabelGrowth ((h L hL).2 q)⟩

/-- A sharpened family has the value-offset profile of its source family: the profile reads only
the ordinary tests of the members, which the sharpening keeps.
Source: 02-flags.tex:288–336; 03-separation.tex:1146–1166. -/
private theorem sharpSelectedHistoryFamily_valueOffsetProfile
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) {x : ℕ → Space n} {center : ℕ → ℝ}
    (h : S.ValueOffsetProfile x center) :
    (sharpSelectedHistoryFamily (t₀ := t₀) (e := e) S).ValueOffsetProfile x center := by
  unfold SelectedHistoryFamily.ValueOffsetProfile at h ⊢
  exact h

/-- A sharpened family has the slow value-offset profile of its source family: the profile reads
only the ordinary tests and working anchors of the members, which the sharpening keeps.
Source: 02-flags.tex:288–336; 03-separation.tex:1146–1166; 04-calculus.tex:704–790. -/
private theorem sharpSelectedHistoryFamily_slowValueOffsetProfile
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily V rateConstant R) {x : ℕ → Space n} {center : ℕ → ℝ}
    (h : S.SlowValueOffsetProfile x center) :
    (sharpSelectedHistoryFamily (t₀ := t₀) (e := e) S).SlowValueOffsetProfile x center := by
  unfold SelectedHistoryFamily.SlowValueOffsetProfile at h ⊢
  exact h

/-- An ordinary room fit of the source core is one of the sharp core: the two cores have the same
terminal labels and coefficients, and only the cutoffs differ.
Source: 03-separation.tex:91–98,1146–1162. -/
private theorem sharpOrdinaryRoomFits {R R' : PacketRequest m n k b}
    (h : OrdinaryRoomFits C R R') : OrdinaryRoomFits (sharpCore C t₀ e) R R' := by
  refine ⟨?_, h.2⟩
  intro sign α hterminal hnew
  have hnewBase : PacketRequest.NewLabel C R R' sign α := by
    simpa [PacketRequest.NewLabel, sharpCore] using hnew
  exact h.1 sign α hterminal hnewBase

/-- The family clauses of the sharp core. Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374. -/
theorem sharp_forwardFamilies {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V) :
    ForwardFamilyClauses (sharpAvailability (t₀ := t₀) (e := e) V) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := sharpAvailability (t₀ := t₀) (e := e) V) id U.rateConstant
        U.growthBound) := by
  refine ⟨?_, ?_, ?_, sharp_rebase U⟩
  · intro R S' hcert R' hLater held hOrd hFit background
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
    have hFitBase : OrdinaryRoomFits C R R' := by
      refine ⟨?_, hFit.2⟩
      intro sign α hterminal hnew
      have hnewBase : PacketRequest.NewLabel C R R' sign α := by
        simpa [PacketRequest.NewLabel, sharpCore] using hnew
      exact hFit.1 sign α hterminal hnewBase
    rcases U.forward_families.successors R S hUS R' hLater held hOrd hFitBase background with
      ⟨R'', hRefines, hLater'', hOrd'', hJoins, hCollar, minShift, hMinShift, hBackstep,
        hContinue⟩
    refine ⟨R'', hRefines, hLater'', sharpOrdinaryRoomFits hOrd'', hJoins, hCollar, minShift,
      hMinShift, hBackstep, ?_⟩
    intro shift hshift
    rcases hContinue shift hshift with
      ⟨S₀, hExact, hStartFloor, hSuccessor, hExpressions, hClock, hPhase, hCertified, hGrowth⟩
    refine ⟨sharpSelectedHistoryFamily S₀, sharpSelectedHistoryFamily_exact S₀ hExact, ?_, ?_, ?_,
      hClock, hPhase, sharpSelectedHistoryFamily_certified U S₀ hCertified,
      sharpSelectedHistoryFamily_growthAt S₀ hGrowth⟩
    · simpa only [SelectedHistoryFamily.StartFloor, sharpSelectedHistoryFamily] using hStartFloor
    · intro q
      rcases hSuccessor q with ⟨hpath, hanchor, hlift, hjoins⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [SamePacketPath, sharpSelectedHistoryFamily, htests q] using hpath
      · simpa [sharpSelectedHistoryFamily, htests q] using hanchor
      · simpa [sharpSelectedHistoryFamily, sharpEvaluation, hlifts q] using hlift
      · intro sign j hj
        have hjoin := hjoins sign j hj
        rw [htests q] at hjoin
        exact hjoin
    · intro ex hex
      obtain ⟨ex₀, hex₀, heq₀⟩ := hthreshold₂ ex hex
      obtain ⟨ex₁, hex₁, heq₁⟩ := hExpressions ex₀ hex₀
      exact ⟨ex₁, hex₁, heq₀.trans heq₁⟩
  · intro K hK hmem A p M R₀ hR₀
    obtain ⟨room, hopen, hb, hprobe⟩ :=
      U.forward_families.probes K hK hmem (unsharpRegime A) p M R₀ hR₀
    refine ⟨room, hopen, hb, ?_⟩
    intro t ht hconstraint
    rcases hprobe t ht hconstraint with
      ⟨R₁, R, S, T, lead, hGrow, hRefines, hJoins, hroom, hsmall, hlead, hleadTendsto,
        hanchor, hpoint, hinput, hlift, happrox, hordinaryConstraint, hcertified, hgrowth,
        hprof, hindex⟩
    rcases hindex with ⟨index, hindexMono, hfree⟩
    exact ⟨R₁, R, sharpSelectedHistoryFamily S, sharpTargets T, lead, hGrow, hRefines, hJoins,
      hroom, hsmall, hlead, hleadTendsto, hanchor, hpoint, hinput, hlift, happrox,
      hordinaryConstraint, sharpSelectedHistoryFamily_certified U S hcertified,
      sharpSelectedHistoryFamily_growthAt S hgrowth,
      sharpSelectedHistoryFamily_valueOffsetProfile S hprof, ⟨index, hindexMono, hfree⟩⟩
  · intro p M R T hconstraint
    obtain ⟨σ, lead, S, hmono, hlead, hleadTendsto, hanchor, hinput, hlift, hslow,
      hordinaryConstraint, hcertified, hgrowth, hprof⟩ :=
      U.forward_families.aimed p M R (unsharpTargets T)
        (by simpa [unsharpTargets] using hconstraint)
    exact ⟨σ, lead, sharpSelectedHistoryFamily S, hmono, hlead, hleadTendsto, hanchor, hinput,
      hlift, (fun b hb => hslow b hb),
      hordinaryConstraint, sharpSelectedHistoryFamily_certified U S hcertified,
      sharpSelectedHistoryFamily_growthAt S hgrowth,
      sharpSelectedHistoryFamily_slowValueOffsetProfile S hprof⟩


end Hilbert16.OrdinaryPacketPackages
