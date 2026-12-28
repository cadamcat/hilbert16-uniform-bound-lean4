import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutResponse
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.Retest.FormalArray
/-! # Restriction that retains the ordinary request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.ProductRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (D : ProductRoom C)
  (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)

def freePlan (R : PacketRequest m n k b) : PlannedPacketRequest D.core R where
  working := (plan R).working
  refines := (plan R).refines
  comparisons := (plan R).comparisons
  comparisons_clockFree := (plan R).comparisons_clockFree
  buffer_requests := (plan R).buffer_requests
  safe_interval := (plan R).safe_interval
  collar_window := (plan R).collar_window
  truncation := (plan R).truncation
  truncation_terms := (plan R).truncation_terms
  child_use := (plan R).child_use
  backgroundTruncation := (plan R).backgroundTruncation
  backgroundTruncation_terms := (plan R).backgroundTruncation_terms
  background_child_use := (plan R).background_child_use

theorem freeCoherence {order : ℕ} (H : PacketCoherence C order plan) :
    PacketCoherence D.core order (D.freePlan plan) where
  identifies := by
    intro R R' ι ι' A A' E E' hA hA'
    obtain ⟨H₁, H₂, h₁, h₂, hid⟩ := H.identifies R R' ι ι' A A'
      (fun i => D.ofEval (E i)) (fun i => D.ofEval (E' i)) hA hA'
    refine ⟨H₁, H₂, h₁, h₂, ?_⟩
    intro i i' z a ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    have h := hid i i' z (D.ofAtom a)
    cases a <;> exact h ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
  identifies_flag := by
    intro R R' ι ι' A A' E E' hA hA'
    obtain ⟨H₁, H₂, h₁, h₂, hid⟩ := H.identifies_flag R R' ι ι' A A'
      (fun i => D.ofFlagAtomEval (E i)) (fun i => D.ofFlagAtomEval (E' i)) hA hA'
    refine ⟨H₁, H₂, h₁, h₂, ?_⟩
    intro i i' z a ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    cases a with
    | backgroundRaw l s α =>
      exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    | background s j l =>
      exact hid i i' z (.background s j l) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    | logarithm s j l =>
      exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'
    | cutoff c => exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hprim hz hz' hr hr' r r'

/-- Availability of the old core restricts. -/
def freeAvailability (V : PacketAvailability C plan) :
    PacketAvailability D.core (D.freePlan plan) where
  History := V.History
  state h := D.toState (V.state h)
  free_rules := V.free_rules
  next := V.next
  requested := V.requested
  compatible := V.compatible
  initial_joins R := V.initial_joins R
  extension_joins := V.extension_joins
  clock_expression := V.clock_expression
  gap_expressions := V.gap_expressions
  same_path := V.same_path
  anchor := V.anchor
  lifts := V.lifts
  joins := V.joins
  join_collars := V.join_collars
  collar_window := V.collar_window
  through_anchors := by
    intro R T
    obtain ⟨I, history, hh⟩ := V.through_anchors R (D.ofTargets T)
    exact ⟨D.toTests I, history, hh⟩

private def rebaseSelected {rate : ℝ} {R : PacketRequest m n k b}
    (V : PacketAvailability C plan) (S : SelectedHistoryFamily V rate R) :
    SelectedHistoryFamily (D.freeAvailability plan V) rate R where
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
    U.TransportCertificate (V' := D.freeAvailability plan V) id U.rateConstant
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
    {S : SelectedHistoryFamily (D.freeAvailability plan V) rate R}
    {S₀ : SelectedHistoryFamily V rate R₀}
    (hImage : SelectedHistoryFamily.ImageAlong
      (V := V) (V' := D.freeAvailability plan V)
      (fun h : (D.freeAvailability plan V).History => h) S₀ S) : R₀ = R := by
  have hHistory : ∀ q, S.history q = S₀.history q := hImage.1
  calc
    R₀ = (V.state (S₀.history 0)).request := (S₀.request 0).symm
    _ = ((D.freeAvailability plan V).state (S.history 0)).request := by
      rw [hHistory 0]
      rfl
    _ = R := S.request 0

private theorem rebaseSourceTestEq {V : PacketAvailability C plan} {rate : ℝ}
    {R R₀ : PacketRequest m n k b}
    {S : SelectedHistoryFamily (D.freeAvailability plan V) rate R}
    {S₀ : SelectedHistoryFamily V rate R₀}
    (hImage : SelectedHistoryFamily.ImageAlong
      (V := V) (V' := D.freeAvailability plan V)
      (fun h : (D.freeAvailability plan V).History => h) S₀ S)
    (hR : R₀ = R) (q : ℕ) :
    S.family.test q = (hR ▸ S₀).family.test q := by
  subst R₀
  have hHistory : ∀ q, S.history q = S₀.history q := hImage.1
  have ht : HEq ((V.state (S₀.history q)).family.test ()) (S.family.test q) := by
    rw [← hHistory q]
    simpa [ProductRoom.freeAvailability, ProductRoom.toState] using S.tests q
  have hs := S₀.tests q
  exact eq_of_heq (ht.symm.trans hs)

theorem free_rebase {V : PacketAvailability C plan}
    (U : UniformForwardAnchorProduction C plan V) :
    CertifiedRebaseClause (D.freeAvailability plan V) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := D.freeAvailability plan V) id U.rateConstant
        U.growthBound) := by
  intro R S hS R' hLater hHeld hVals hFit hBackground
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
    hNext⟩ := U.forward_families.rebase R S₀ hCertified R' hLater hHeld hValsC hFitC hBackground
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
            (((D.freeAvailability plan V).state (S.history q)).evaluation ()).lift :=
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

theorem free_forwardFamilies {V : PacketAvailability C plan}
    (U : UniformForwardAnchorProduction C plan V) :
    ForwardFamilyClauses (D.freeAvailability plan V) U.rateConstant U.growthBound
      (U.TransportCertificate (V' := D.freeAvailability plan V) id U.rateConstant
        U.growthBound) := by
  refine ⟨?_, ?_, ?_, D.free_rebase plan U⟩
  · intro R S hS R' hLater hHeld hOrd hFit hBackground
    rcases hS with ⟨⟨R₀, S₀, hImage, hCertified⟩, _hGrowth⟩
    have hR : R₀ = R := rebaseSourceRequestEq (D := D) (plan := plan) hImage
    subst R₀
    have hTest := fun q =>
      rebaseSourceTestEq (D := D) (plan := plan) hImage rfl q
    have hFitC : OrdinaryRoomFits C R R' := by
      refine ⟨?_, hFit.2⟩
      intro sign α hterm hnew
      exact hFit.1 sign α hterm (by
        simpa [PacketRequest.NewLabel, ProductRoom.core] using hnew)
    obtain ⟨R'', hRefines, hLater', hFit'', hJoins, hCollar, minShift, hminShift, hback,
      hNext⟩ := U.forward_families.successors R S₀ hCertified R' hLater hHeld hOrd hFitC hBackground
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
              (((D.freeAvailability plan V).state (S.history q)).evaluation ()).lift :=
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
    let S' := D.rebaseSelected plan V S
    have hKsubset : Ksmall ⊆ K := Set.inter_subset_left
    refine ⟨R₁, R, S', T', lead, hExt, hRefine, hjoins, Set.Subset.trans hRlarge hKsubset,
      hsmall, hlead, hleadT, hanchor, hpoint, hinput, ?_, happrox, hordinary, ?_, ?_, ?_, ?_⟩
    · simpa [S', rebaseSelected, ProductRoom.toEval, ProductRoom.core, T'] using hlift
    · exact D.rebaseSelected_certificate plan V U S hcert
    · exact D.rebaseSelected_growthAt plan V S hgrowth
    · exact hprof
    · exact ⟨index, hindex.1, hindex.2⟩
  · intro p M R T hconstraint
    obtain ⟨σ, lead, S, hσ, hlead, hleadT, hanchor, hinput, hlift, hslow, hordinary, hcert,
      hgrowth, hprof⟩ :=
      U.forward_families.aimed p M R (D.ofTargets T) (by
      simpa [ProductRoom.freePlan, ProductRoom.ofTargets] using hconstraint)
    let S' := D.rebaseSelected plan V S
    refine ⟨σ, lead, S', hσ, hlead, hleadT, hanchor, ?_, ?_, hslow, hordinary, ?_, ?_, ?_⟩
    · exact hinput
    · simpa [S', rebaseSelected, ProductRoom.toEval, ProductRoom.core,
        ProductRoom.ofTargets] using hlift
    · exact D.rebaseSelected_certificate plan V U S hcert
    · exact D.rebaseSelected_growthAt plan V S hgrowth
    · exact hprof

def freeForward {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    (W : PacketRegimeWitness D.core) :
    UniformForwardAnchorProduction D.core (D.freePlan plan) (D.freeAvailability plan V) where
  targets R := W.targets_nonempty _
  growthBound := U.growthBound
  growthBound_sameShape := U.growthBound_sameShape
  rateConstant := U.rateConstant
  rateConstant_positive := U.rateConstant_positive
  certified := U.TransportCertificate (V' := D.freeAvailability plan V) id U.rateConstant
    U.growthBound
  certified_background := by
    intro R S certified
    obtain ⟨⟨R₀, S₀, image, old⟩, _⟩ := certified
    obtain rfl := rebaseSourceRequestEq (D := D) (plan := plan) image
    exact U.certified_background _ S₀ old
  certified_background_later := by
    intro R S certified Q later kept fit
    obtain ⟨⟨R₀, S₀, image, old⟩, _⟩ := certified
    obtain rfl := rebaseSourceRequestEq (D := D) (plan := plan) image
    exact U.certified_background_later _ S₀ old Q later kept fit
  certified_growth := fun _ _ h => h.2
  forward_families := D.free_forwardFamilies plan U
  produce := by
    intro R T
    obtain ⟨I, ⟨hB⟩, ⟨hG⟩, hF, hrate, hgrowth, history, hh⟩ :=
      U.produce R (D.ofTargets T)
    refine ⟨D.toTests I, ⟨D.toDifferentiatedBounds hB⟩, ⟨D.toGeometry hG⟩, hF, hrate,
      fun L hL => D.toLabelGrowth (hgrowth L hL), history, ?_⟩
    intro q
    obtain ⟨h1, h2, h3, h4⟩ := hh q
    exact ⟨h1, h2, h3, fun L hL => D.toLabelGrowth (h4 L hL)⟩
  next_growth h R' hr words L hL := D.toLabelGrowth (U.next_growth h R' hr words L hL)
  subspace_produce := by
    intro p M R T hT
    obtain ⟨I, ⟨profile⟩, hI, ⟨hB⟩, ⟨hG⟩, hF, hrate, hgrowth, history, hh⟩ :=
      U.subspace_produce p M R (D.ofTargets T) hT
    refine ⟨D.toTests I,
      ordinaryAnchorProfileData_transport I (D.toTests I) profile rfl rfl
        (fun _ _ _ => Set.Subset.rfl) (fun _ => le_rfl) (fun _ => rfl)
        (fun _ => le_rfl) profile.values,
      hI, ⟨D.toDifferentiatedBounds hB⟩, ⟨D.toGeometry hG⟩, hF, hrate,
      fun L hL => D.toLabelGrowth (hgrowth L hL), history, ?_⟩
    intro q
    obtain ⟨h1, h2, h3, h4⟩ := hh q
    exact ⟨h1, h2, h3, fun L hL => D.toLabelGrowth (h4 L hL)⟩

def freeData (P : PacketData C) (W : PacketRegimeWitness D.core)
    (ordinary : ∀ t, t ∈ D.ordinary) : PacketData D.core where
  regime := W
  plan := D.freePlan P.plan
  familyRooms := fun R ι A => P.familyRooms R ι A
  carrier := P.carrier.transfer _ D.core_real_subset (fun _ _ => rfl) fun _ _ => rfl
  familyReserve := P.familyReserve
  familyReserve_nonnegative := P.familyReserve_nonnegative
  familyRooms_angular R ι A admission E :=
    P.familyRooms_angular R ι A admission (fun i => D.ofFlagEval (E i))
  coherenceOrder := P.coherenceOrder
  coherence := D.freeCoherence P.plan P.coherence
  availability := D.freeAvailability P.plan P.availability
  uniform_forward_anchors := D.freeForward P.plan P.uniform_forward_anchors W
  ordinary_room := fun _ t _ => ordinary t
  independent_tests := by
    intro R T
    obtain ⟨I⟩ := P.independent_tests R (D.ofTargets T)
    exact ⟨D.toTests I⟩
  planned_response := fun R ι A hA hr E =>
    let Rs := P.planned_response R ι A hA hr (fun i => D.ofFlagEval (E i))
    { family := Rs.family
      evaluation := fun i => D.toEval (Rs.evaluation i)
      bounds := D.toDifferentiatedBounds Rs.bounds
      same_inputs := Rs.same_inputs
      domain_subset := Rs.domain_subset
      side_weight := Rs.side_weight
      side_power := Rs.side_power
      epsilon := Rs.epsilon
      contours := Rs.contours
      side_defining := Rs.side_defining
      cutoff_overlap := Rs.cutoff_overlap
      threshold := Rs.threshold
      threshold_expressions := Rs.threshold_expressions
      seed_coverage := Rs.seed_coverage
      retained_threshold_expressions := Rs.retained_threshold_expressions
      family_threshold_expressions := Rs.family_threshold_expressions
      family_ready := Rs.family_ready
      family_logarithm := Rs.family_logarithm
      full_forward_ray := Rs.full_forward_ray
      lifts := Rs.lifts }
  planned_transition := fun R ι A hA hr E t ht =>
    P.planned_transition R ι A hA hr (fun i => D.ofFlagEval (E i)) t ht
  planned_background := fun R ι A hA hr E l sign j t ht =>
    P.planned_background R ι A hA hr (fun i => D.ofFlagEval (E i)) l sign j t ht
  planned_growth := fun R ι A hA hr E L hL =>
    D.toLabelGrowth (P.planned_growth R ι A hA hr (fun i => D.ofFlagEval (E i)) L
      hL)

#print axioms freeData

end Hilbert16.OrdinaryPacketPackages.ProductRoom
