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
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.Retest.FormalArray
/-! # Same-path rebase of a restricted core -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

namespace ProductRoom

variable (D : ProductRoom C)

variable (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)

private def rebaseSelected {rate : ℝ} {R : PacketRequest m n k b}
    (V : PacketAvailability C plan) (S : SelectedHistoryFamily V rate R) :
    SelectedHistoryFamily (D.restrictedAvailability plan V) rate R where
  family := S.family
  evaluation q := D.toEval (S.evaluation q)
  bounds := D.toDifferentiatedBounds S.bounds
  history := S.history
  request := by
    intro q
    change (D.toState (V.state (S.history q))).request = R
    exact S.request q
  tests := by
    intro q
    change HEq ((D.toState (V.state (S.history q))).family.test ()) (S.family.test q)
    exact S.tests q
  lifts := by
    intro q
    change ((D.toEval ((V.state (S.history q)).evaluation ())).lift) =
      ((D.toEval (S.evaluation q)).lift)
    exact S.lifts q
  forward := S.forward
  clock_split := S.clock_split
  controls := S.controls
  anchors_far := S.anchors_far
  rate := S.rate

private theorem rebaseSelected_certificate {R : PacketRequest m n k b}
    (V : PacketAvailability C plan) (U : UniformForwardAnchorProduction C plan V)
    (S : SelectedHistoryFamily V U.rateConstant R) (hS : U.certified R S) :
    U.TransportCertificate (V' := D.restrictedAvailability plan V) id U.rateConstant
      U.growthBound R (D.rebaseSelected plan V S) := by
  refine ⟨⟨R, S, ?_, hS⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro q
      rfl
    · intro e he
      exact ⟨e, he, rfl⟩
    · intro e he
      exact ⟨e, he, rfl⟩
  · intro L hL
    exact D.toLabelGrowth (U.certified_growth R S hS L hL)

private theorem rebaseSelected_growthAt {rate : ℝ} {R R₀ : PacketRequest m n k b}
    (V : PacketAvailability C plan) (S : SelectedHistoryFamily V rate R)
    {g : PacketRequest m n k b → ℝ} (h : S.GrowthAt R₀ g) :
    (D.rebaseSelected plan V S).GrowthAt R₀ g := by
  intro L hL
  obtain ⟨h1, h2⟩ := h L hL
  exact ⟨D.toLabelGrowth h1, fun q => D.toLabelGrowth (h2 q)⟩

private theorem rebaseSourceRequestEq {V : PacketAvailability C plan} {rate : ℝ}
    {R R₀ : PacketRequest m n k b}
    {S : SelectedHistoryFamily (D.restrictedAvailability plan V) rate R}
    {S₀ : SelectedHistoryFamily V rate R₀}
    (hImage : SelectedHistoryFamily.ImageAlong
      (V := V) (V' := D.restrictedAvailability plan V)
      (fun h : (D.restrictedAvailability plan V).History => h) S₀ S) : R₀ = R := by
  have hHistory : ∀ q, S.history q = S₀.history q := hImage.1
  calc
    R₀ = (V.state (S₀.history 0)).request := (S₀.request 0).symm
    _ = ((D.restrictedAvailability plan V).state (S.history 0)).request := by
      rw [hHistory 0]
      rfl
    _ = R := S.request 0

private theorem rebaseSourceTestEq {V : PacketAvailability C plan} {rate : ℝ}
    {R R₀ : PacketRequest m n k b}
    {S : SelectedHistoryFamily (D.restrictedAvailability plan V) rate R}
    {S₀ : SelectedHistoryFamily V rate R₀}
    (hImage : SelectedHistoryFamily.ImageAlong
      (V := V) (V' := D.restrictedAvailability plan V)
      (fun h : (D.restrictedAvailability plan V).History => h) S₀ S)
    (hR : R₀ = R) (q : ℕ) :
    S.family.test q = (hR ▸ S₀).family.test q := by
  subst R₀
  have hHistory : ∀ q, S.history q = S₀.history q := hImage.1
  have ht : HEq ((V.state (S₀.history q)).family.test ()) (S.family.test q) := by
    rw [← hHistory q]
    simpa [ProductRoom.restrictedAvailability, ProductRoom.toState] using S.tests q
  have hs := S₀.tests q
  exact eq_of_heq (ht.symm.trans hs)

/-- The same-path rebase clause of a restricted core.
Source: 03-separation.tex:91–98,106–112,1211–1287,1335–1354; 04-calculus.tex:46–77. -/
theorem restricted_rebase {V : PacketAvailability C plan}
    (U : UniformForwardAnchorProduction C plan V) :
    CertifiedRebaseClause (D.restrictedAvailability plan V) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := D.restrictedAvailability plan V) id U.rateConstant
        U.growthBound) := by
  intro R S hS R' hLater held hVals hFit background
  rcases hS with ⟨⟨R₀, S₀, hImage, hCertified⟩, _hGrowth⟩
  have hR : R₀ = R := rebaseSourceRequestEq (D := D) (plan := plan) hImage
  subst R₀
  have hTest : ∀ q, S.family.test q = S₀.family.test q := fun q =>
    rebaseSourceTestEq (D := D) (plan := plan) hImage rfl q
  have hValsC : ∀ q sign (j : Fin m) z, z ∈ ((S₀.family.test q).geometry.room sign j).domain →
      (S₀.family.test q).ordinary.value z ∈ R'.ordinary.larger := by
    intro q sign j z hz
    have h := hVals q sign j z (by rw [hTest q]; exact hz)
    rwa [hTest q] at h
  have hFitC : OrdinaryRoomFits C (R.withRoom R'.ordinary) R' := by
    refine ⟨?_, hFit.2⟩
    intro sign α hterm hnew
    exact hFit.1 sign α hterm (by simpa [PacketRequest.NewLabel, ProductRoom.core] using hnew)
  obtain ⟨R'', hRefines, hLater', hFit'', hJoins, hCollar, minShift, hminShift, hback,
    hNext⟩ := U.forward_families.rebase R S₀ hCertified R' hLater held
    hValsC hFitC background
  refine ⟨R'', hRefines, hLater', hFit'', hJoins, hCollar, minShift, hminShift, hback, ?_⟩
  intro shift hshift
  obtain ⟨S₁, hExact, hFloor, hSucc, hExpressions, hScales, hPhase, hCertified₁,
    hGrowth₁⟩ := hNext shift hshift
  let T := D.rebaseSelected plan V S₁
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨bounds, hb⟩ := hExact q
    refine ⟨D.toDifferentiatedBounds bounds, ?_⟩
    change D.toState (V.state (S₁.history q)) = _
    rw [hb]
    rfl
  · simpa [SelectedHistoryFamily.StartFloor, T, rebaseSelected] using hFloor
  · intro q
    obtain ⟨hpath, hanchor, hlift, hjoins⟩ := hSucc q
    have hInputLift : (S.evaluation q).lift = (S₀.evaluation q).lift := by
      calc
        (S.evaluation q).lift =
            (((D.restrictedAvailability plan V).state (S.history q)).evaluation ()).lift :=
          (S.lifts q).symm
        _ = ((V.state (S₀.history q)).evaluation ()).lift := by
          rw [← hImage.1 q]
          rfl
        _ = (S₀.evaluation q).lift := S₀.lifts q
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [SamePacketPath, T, rebaseSelected, hTest q] using hpath
    · simpa [T, rebaseSelected, hTest q] using hanchor
    · calc
        (T.evaluation q).lift = (S₁.evaluation q).lift := rfl
        _ = (S₀.evaluation q).lift := hlift
        _ = (S.evaluation q).lift := hInputLift.symm
    · rw [hTest q]
      exact hjoins
  · intro e he
    obtain ⟨t, ht, het⟩ := hImage.2.2 e he
    obtain ⟨u, hu, htu⟩ := hExpressions t ht
    exact ⟨u, hu, het.trans htu⟩
  · exact hScales
  · exact hPhase
  · exact D.rebaseSelected_certificate plan V U S₁ hCertified₁
  · exact D.rebaseSelected_growthAt plan V S₁ hGrowth₁

end ProductRoom

end Hilbert16.OrdinaryPacketPackages
