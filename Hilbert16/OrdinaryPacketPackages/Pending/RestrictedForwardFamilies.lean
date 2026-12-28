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
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedRebase
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.Retest.FormalArray
/-! # Forward family clauses of a restricted core -/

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

private def restrictedSelected {rate : ℝ} {R : PacketRequest m n k b}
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

private theorem restrictedSelected_certificate {R : PacketRequest m n k b}
    (V : PacketAvailability C plan) (U : UniformForwardAnchorProduction C plan V)
    (S : SelectedHistoryFamily V U.rateConstant R) (hS : U.certified R S) :
    U.TransportCertificate (V' := D.restrictedAvailability plan V) id U.rateConstant U.growthBound R
      (D.restrictedSelected plan V S) := by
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

private theorem restricted_source_request_eq {V : PacketAvailability C plan} {rate : ℝ}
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

private theorem restricted_source_test_eq {V : PacketAvailability C plan} {rate : ℝ}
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

/-- Growth extensions of a request are growth extensions of its cut. This is the same
argument as `growthExtension_cut` of the restriction data, repeated here so that this file
needs no later import. -/
private theorem cutGrowthExtension {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    L.GrowthExtension (D.cut R) where
  refines := packetRequest_refines_trans h.refines (D.refines_cut R)
  retainedJoins := h.retainedJoins
  derivatives := h.derivatives
  maximumJoinEpsilon := h.maximumJoinEpsilon
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

/-- Growth of a selected family at a request is growth of its restricted copy at that request. -/
private theorem restrictedSelected_growthAt {rate : ℝ} {R R₀ : PacketRequest m n k b}
    (V : PacketAvailability C plan) (S : SelectedHistoryFamily V rate R)
    {g : PacketRequest m n k b → ℝ} (h : S.GrowthAt R₀ g) :
    (D.restrictedSelected plan V S).GrowthAt R₀ g := by
  intro L hL
  obtain ⟨h1, h2⟩ := h L hL
  exact ⟨D.toLabelGrowth h1, fun q => D.toLabelGrowth (h2 q)⟩

/-- Growth at the cut of a request is growth of the restricted copy at that request. -/
private theorem restrictedSelected_growthAt_cut {rate : ℝ} {R Q : PacketRequest m n k b}
    (V : PacketAvailability C plan) (S : SelectedHistoryFamily V rate Q)
    {g : PacketRequest m n k b → ℝ} (h : S.GrowthAt (D.cut R) g) :
    (D.restrictedSelected plan V S).GrowthAt R g := by
  intro L hL
  obtain ⟨h1, h2⟩ := h L (D.cutGrowthExtension hL)
  exact ⟨D.toLabelGrowth h1, fun q => D.toLabelGrowth (h2 q)⟩

/-- The family clauses of the restricted core.
Source: 03-separation.tex:91–105,1148–1166,1211–1299,1335–1374. -/
theorem restricted_forwardFamilies {V : PacketAvailability C plan}
    (U : UniformForwardAnchorProduction C plan V) :
    ForwardFamilyClauses (D.restrictedAvailability plan V) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := D.restrictedAvailability plan V) id U.rateConstant
        U.growthBound) := by
  refine ⟨?_, ?_, ?_, D.restricted_rebase plan U⟩
  · intro R S hS R' hLater held hOrd hFit background
    rcases hS with ⟨⟨R₀, S₀, hImage, hCertified⟩, _hGrowth⟩
    have hR : R₀ = R := restricted_source_request_eq (D := D) (plan := plan) hImage
    subst R₀
    have hTest := fun q =>
      restricted_source_test_eq (D := D) (plan := plan) hImage rfl q
    have hFitC : OrdinaryRoomFits C R R' := by
      refine ⟨?_, hFit.2⟩
      intro sign α hterm hnew
      exact hFit.1 sign α hterm (by
        simpa [PacketRequest.NewLabel, ProductRoom.core] using hnew)
    obtain ⟨R'', hRefines, hLater', hFit'', hJoins, hCollar, minShift, hminShift, hback,
      hNext⟩ := U.forward_families.successors R S₀ hCertified R' hLater held hOrd hFitC background
    refine ⟨R'', hRefines, hLater', hFit'', hJoins, hCollar, minShift, hminShift, hback, ?_⟩
    intro shift hshift
    obtain ⟨S₁, hExact, hFloor, hSucc, hExpressions, hScales, hPhase, hCertified₁,
      hGrowth₁⟩ := hNext shift hshift
    let T := D.restrictedSelected plan V S₁
    refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      obtain ⟨bounds, hb⟩ := hExact q
      refine ⟨D.toDifferentiatedBounds bounds, ?_⟩
      change D.toState (V.state (S₁.history q)) = _
      rw [hb]
      rfl
    · simpa [SelectedHistoryFamily.StartFloor, T, restrictedSelected] using hFloor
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
      · simpa [SamePacketPath, T, restrictedSelected, hTest q] using hpath
      · simpa [T, restrictedSelected, hTest q] using hanchor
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
    · exact D.restrictedSelected_certificate plan V U S₁ hCertified₁
    · exact D.restrictedSelected_growthAt plan V S₁ hGrowth₁
  · intro K hK hKnhds A p M R₀ hR₀
    let bC : ComplexSpace n := fun j => (b j : ℂ)
    let realPart : ComplexSpace n → Space n := fun z j => (z j).re
    have hrealPart : Continuous realPart :=
      continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
    let O : Set (ComplexSpace n) := realPart ⁻¹' D.ordinary
    have hO : IsOpen O := D.ordinary_open.preimage hrealPart
    have hbO : bC ∈ O := by
      change (fun j => ((b j : ℂ).re)) ∈ D.ordinary
      simpa using D.ordinary_contains
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO bC hbO
    let Ksmall : Set (ComplexSpace n) := K ∩ Metric.closedBall bC (ε / 2)
    have hclosed : Metric.closedBall bC (ε / 2) ∈ 𝓝 bC :=
      Filter.mem_of_superset (Metric.ball_mem_nhds bC (ε := ε / 2) (by positivity)) (by
        intro z hz
        exact Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hz)))
    have hKsmallN : Ksmall ∈ 𝓝 bC := by
      simpa [Ksmall] using Filter.inter_mem hKnhds hclosed
    have hKsmallCompact : IsCompact Ksmall := by
      exact hK.inter (isCompact_closedBall bC (ε / 2))
    let A₀ : PacketRegimeWitness C := {
      point := A.point
      admissible := fun q => D.real_subset (A.admissible q)
      ordinary_converges := A.ordinary_converges
      flag := A.flag
      flag_saturated := A.flag_saturated
      flag_scale := by
        intro q i
        simpa [ProductRoom.core] using A.flag_scale q i
      flag_background := by
        intro q i
        simpa [ProductRoom.core] using A.flag_background q i }
    obtain ⟨room, hroomOpen, hroomB, hroomData⟩ :=
      U.forward_families.probes Ksmall hKsmallCompact hKsmallN A₀ p M R₀ hR₀
    let room' : Set (Space n) := room ∩ D.ordinary
    have hroom'Open : IsOpen room' := hroomOpen.inter D.ordinary_open
    have hroom'B : b ∈ room' := ⟨hroomB, D.ordinary_contains⟩
    refine ⟨room', hroom'Open, hroom'B, ?_⟩
    intro t ht hconstraint
    obtain ⟨R₁, R, S, T, lead, hExt, hRefine, hjoins, hRlarge, hsmall, hlead, hleadT,
      hanchor, hpoint, hinput, hlift, happrox, hordinary, hcert, hgrowth, hprof, index,
      hindex⟩ := hroomData t ht.1 hconstraint
    have hsmallLarge : R.ordinary.smaller ⊆ R.ordinary.larger :=
      Set.Subset.trans subset_closure R.ordinary.closure_inside
    have hTinside : (fun j => (t j : ℂ)) ∈ Ksmall :=
      Set.Subset.trans hsmallLarge hRlarge hsmall
    have htball : (fun j => (t j : ℂ)) ∈ Metric.closedBall bC (ε / 2) := hTinside.2
    have htOpen : (fun j => (t j : ℂ)) ∈ Metric.ball bC ε := by
      apply Metric.mem_ball.mpr
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp htball) (by linarith)
    have htD : t ∈ D.ordinary := by
      have h := hball htOpen
      change realPart (fun j => (t j : ℂ)) ∈ D.ordinary at h
      simpa [realPart] using h
    have hTordinary : ∀ q,
        (fun j => T.point q (Fin.castAdd k j)) ∈ D.ordinary := by
      intro q
      have heq : (fun j => T.point q (Fin.castAdd k j)) = t := by
        funext j
        exact hpoint q j
      rw [heq]
      exact htD
    have hTfree : ∀ q,
        (fun j => T.point q (Fin.natAdd n j)) ∈ D.free := by
      intro q
      have hadm := A.admissible (index q)
      change _ ∧ _ at hadm
      rw [hindex.2 q]
      exact hadm.2
    have hTreal : ∀ q, T.point q ∈ D.real := fun q => ⟨hTordinary q, hTfree q⟩
    let T' : PacketTargets D.core R := {
      firstBand := T.firstBand
      firstBand_zero := T.firstBand_zero
      point := T.point
      point_admissible := hTreal
      lift := T.lift
      lift_real := by
        intro q
        simpa [ProductRoom.core] using T.lift_real q
      central := by
        intro q
        simpa [ProductRoom.core] using T.central q
      logarithm := by
        intro q i
        simpa [ProductRoom.core] using T.logarithm q i
      background := by
        intro q i
        simpa [ProductRoom.core] using T.background q i
      logarithm_real := T.logarithm_real
      background_real := T.background_real
      ordinary_range := T.ordinary_range
      flag := T.flag
      flag_saturated := T.flag_saturated
      flag_scale := T.flag_scale
      flag_background := T.flag_background }
    let S' := D.restrictedSelected plan V S
    have hKsubset : Ksmall ⊆ K := Set.inter_subset_left
    refine ⟨R₁, R, S', T', lead, hExt, hRefine, hjoins, Set.Subset.trans hRlarge hKsubset,
      hsmall, hlead, hleadT, hanchor, hpoint, hinput, ?_, happrox, hordinary, ?_, ?_, ?_, ?_⟩
    · simpa [S', restrictedSelected, ProductRoom.toEval, ProductRoom.core, T'] using hlift
    · exact D.restrictedSelected_certificate plan V U S hcert
    · exact D.restrictedSelected_growthAt plan V S hgrowth
    · exact hprof
    · exact ⟨index, hindex.1, hindex.2⟩
  · intro p M R T hconstraint
    obtain ⟨σ, lead, S, hσ, hlead, hleadT, hanchor, hinput, hlift, hslow, hordinary, hcert,
      hgrowth, hprof⟩ :=
      U.forward_families.aimed p M (D.cut R) (D.ofTargets T) (by
      simpa [ProductRoom.restrictedPlan, ProductRoom.ofTargets] using hconstraint)
    let S' := D.restrictedSelected plan V S
    refine ⟨σ, lead, S', hσ, hlead, hleadT, hanchor, ?_, ?_, hslow, hordinary, ?_, ?_, ?_⟩
    · exact hinput
    · simpa [S', restrictedSelected, ProductRoom.toEval, ProductRoom.core,
        ProductRoom.ofTargets] using hlift
    · exact D.restrictedSelected_certificate plan V U S hcert
    · exact D.restrictedSelected_growthAt_cut plan V S hgrowth
    · exact hprof


end ProductRoom

end Hilbert16.OrdinaryPacketPackages
