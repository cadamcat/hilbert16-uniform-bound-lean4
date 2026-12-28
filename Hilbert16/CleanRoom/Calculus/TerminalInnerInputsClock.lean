import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GoodCollarMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootWidths
import Hilbert16.Separation.CoupledFamilyAssembly
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.UniformInnerInputs
import Hilbert16.Separation.RootLogarithms
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
/-! # The initial inner proxy inputs at the coupled bounds

The inner proxy inputs use only the coupled packet's bounds at this stage.
Their geometric estimates already suppose a point within the band, and the
seam loss holds at the common threshold of the bounds.
Source: `03-separation.tex:270–294,321–433,1335–1374`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.TerminalIsolation (rootCouplingFactor)
open scoped Topology

open private isOpen_coupledDomain_helper stateSeams_glue_of_height_le_good both_signedHeights_le_good
  from Hilbert16.Separation.Pending.UniformInnerInputs

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Assemble the inner proxy inputs at exactly the threshold of the coupled bounds. -/
theorem exists_uniform_inner_inputs_at_bounds {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R)
    (B : DifferentiatedPacketBounds S.family S.evaluation) {p : Fin m} {ell : Space m}
    (L : VanishingModulus) (σ : ∀ q, StateSeams (S.family.test q) B.threshold p)
    (hσ : ∀ q, (σ q).loss = L)
    (hdominance : ∀ q, 2 + (∑ j, |ell j|) ≤ (S.family.test q).geometry.sideWeight)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S.evaluation q)
      (coupledFormula sign j p ell) (((S.family.test q).geometry.room sign j).domain ∩
        (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hsmooth : ∀ q sign j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
      (((S.family.test q).geometry.room sign j).domain ∩
        (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hcentral : ∀ q sign (hroot : C.firstBand ≤ p), AnalyticOnNhd ℂ
      ((piece q sign C.firstBand hroot).jet [])
      (((S.family.test q).geometry.room sign C.firstBand).domain ∩
        (S.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩))
    (hdomain : ∀ q sign (j : Fin m), j ≤ p → ∀ z ∈ (S.family.test q).admittedRegion B.threshold sign j .band,
      (j < p → signedHeight sign z < ((S.family.test q).geometry.room sign j).good z.re +
        ((S.family.test q).geometry.room sign j).collarWidth z.re) →
      z ∈ (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (aligned : ∀ q sign (hr : C.firstBand ≤ p) z,
      z ∈ ((S.family.test q).geometry.room sign C.firstBand).domain →
      (piece q sign C.firstBand hr).jet [] z =
        Hilbert16.RootTargets.rootValue (S.evaluation q) z *
          Hilbert16.PackageProofs.TerminalIsolation.rootCouplingFactor C (S.family.test q) sign p ell z)
    (J : ∀ q sign, PieceJoinErrors (piece q sign) B.threshold)
    (Src : ∀ q sign, GlueSources (S.evaluation q) sign p B.threshold
      ((σ q).glue sign (pieceJets (piece q sign))))
    (N : ℕ) (c K : ℝ) (hc : 0 < c) (hK : 0 < K)
    (hcount : ∀ q sign, (Src q sign).sourceCount ≤ N)
    (hsrc : ∀ q sign i, sourceWithin ((Src q sign).source i) c K)
    (hjoinK : ∀ q sign, (J q sign).joinConstant ≤ K)
    (hjoinc : ∀ q sign, c ≤ (J q sign).joinPrecision)
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hjoins : ∀ j, j < p → j ∈ R.retainedJoins)
    (hnorm : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0)
    (hzeroth : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (htaylor : 2 ≤ R.taylorOrder)
    (hwindow : 0 < p.val → 2 ≤ R.collarWindowConstant)
    (hleading : RootTargets.leadingSideWeight F ≤ R.minimumSideWeight) :
    ∃ I : InnerProxyInputs (coupledFamilyOfPackets B
      (fun q sign => coupledPacketOfSeams (σ q) (hdominance q) (piece q sign) (hdomain q sign) (hsmooth q sign)
        (hcentral q sign) (J q sign) (Src q sign))
      N c K hc hK hcount (fun q sign i => (hsrc q sign i).1)
      (fun q sign i => (hsrc q sign i).2.1) (fun q sign i => (hsrc q sign i).2.2)
      hjoinc hjoinK), I.far.threshold = B.threshold := by
  classical
  have hroot_le : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  let far : CoupledFarThreshold (coupledFamilyOfPackets B
      (fun q sign => coupledPacketOfSeams (σ q) (hdominance q) (piece q sign) (hdomain q sign) (hsmooth q sign)
        (hcentral q sign) (J q sign) (Src q sign))
      N c K hc hK hcount (fun q sign i => (hsrc q sign i).1)
      (fun q sign i => (hsrc q sign i).2.1) (fun q sign i => (hsrc q sign i).2.2)
      hjoinc hjoinK) := {
    threshold := B.threshold
    expressions := B.threshold_expressions
    packet_ready := fun _ _ h => h
  }
  let ε0 : ℝ := (Finset.univ : Finset (Fin m)).inf'
    ⟨C.firstBand, Finset.mem_univ _⟩ S.geometry.epsilon
  have hεpos : 0 < ε0 :=
    (Finset.lt_inf'_iff _).mpr fun j _hj => S.geometry.epsilon_positive j
  have hsidePower := Hilbert16.RootTargets.exists_side_width_power (F := F)
    (Bpow := S.geometry.bufferPower) (C := S.family.commonBound)
  let Ws : ℕ := Classical.choose hsidePower
  have hWs : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ S.family.commonBound →
      G.bufferPower ≤ S.geometry.bufferPower →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Ws * P.rate j u) ≤
          (G.room sign j).sideWidth u :=
    Classical.choose_spec hsidePower
  have hcollarPower := Hilbert16.RootTargets.exists_collar_width_power_uniform (F := F)
    (C := S.family.commonBound) (ε0 := ε0) (Ppow := S.geometry.polylogPower)
    S.family.commonBound_positive hεpos
  let Wc : ℕ := Classical.choose hcollarPower
  have hWc : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ S.family.commonBound →
      G.polylogPower ≤ S.geometry.polylogPower →
      (∀ j, ε0 ≤ G.epsilon j) →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Wc * P.rate j u) ≤
          (G.room sign j).collarWidth u :=
    Classical.choose_spec hcollarPower
  refine ⟨{
    far := far
    raw_labels := hraw
    retained_joins := hjoins
    normalizations := hnorm
    zeroth := hzeroth
    first := hfirst
    polylogPower := S.geometry.polylogPower
    bufferPower := S.geometry.bufferPower
    polylog_bound := S.geometry.polylog_bound
    buffer_bound := S.geometry.buffer_bound
    sideWeight := S.geometry.sideWeight
    side_weight_bound := S.geometry.side_weight_bound
    leading_buffer := fun i r child hfree hlt hpos hzero =>
      Hilbert16.RootTargets.leading_buffer_of_sideWeight F
        (S.family.test i).geometry
        (hleading.trans (S.family.test i).side_weight_guard)
        r child hfree hlt hpos hzero
    epsilon := S.geometry.epsilon
    epsilon_positive := S.geometry.epsilon_positive
    epsilon_fixed := S.geometry.epsilon_fixed
    second_order := fun i => by
      have h1 : 2 ≤ R.jetOrder + R.taylorOrder :=
        htaylor.trans (Nat.le_add_left _ _)
      exact h1.trans (S.family.test i).geometry_order
    taylor_order := fun _ => htaylor
    widthPower := max Ws Wc
    room_widths := by
      intro i sign j u hstart hreadyU
      have hstartRoom := far.room_ready i u hstart hreadyU sign j
      have hside := hWs (S.family.test i).geometry (S.family.geometry_bound i)
        (S.geometry.buffer_bound i) sign j u hstartRoom
      have hεle : ∀ j', ε0 ≤ (S.family.test i).geometry.epsilon j' := by
        intro j'
        rw [S.geometry.epsilon_fixed i j']
        exact Finset.inf'_le S.geometry.epsilon (Finset.mem_univ j')
      have hcollar := hWc (S.family.test i).geometry (S.family.geometry_bound i)
        (S.geometry.polylog_bound i) hεle sign j u hstartRoom
      have href : 1 < (S.family.test i).path.referenceLog j u :=
        (S.family.test i).geometry.reference_positive sign j j u hstartRoom
      have hbase : (1 : ℝ) ≤ 1 + (S.family.test i).path.referenceLog j u := by linarith
      have hrate : 0 < (S.family.test i).path.rate j u :=
        (S.family.test i).geometry.rates_positive sign j u hstartRoom
      exact ⟨Hilbert16.RootTargets.one_div_reference_antitone (P := (S.family.test i).path) hbase hrate
          (le_max_left _ _) hside,
        Hilbert16.RootTargets.one_div_reference_antitone (P := (S.family.test i).path) hbase hrate
          (le_max_right _ _) hcollar⟩
    marginConstant := S.family.commonBound
    marginConstant_positive := S.family.commonBound_positive
    side_margin := by
      intro i sign j u hstart hreadyU
      exact controlled_good_collar_margin S.family S.geometry.epsilon
        S.geometry.epsilon_fixed i sign j u (far.room_ready i u hstart hreadyU sign j)
    collar_upper := fun _hp i sign j u hu => by
      rw [← S.geometry.epsilon_fixed i j]
      exact (S.family.test i).geometry.collar_width_quarter sign j u hu
    collar_window := hwindow
    domains_open := fun i sign => isOpen_coupledDomain_helper (S.family.test i).geometry sign p
    value_overlap := by
      intro i z hz
      obtain ⟨hT, hF, hzT, hzF⟩ := both_signedHeights_le_good hz
      have hvalT := stateSeams_glue_of_height_le_good (σ i) true
        (pieceJets (piece i true)) hz.1 hT
      have hvalF := stateSeams_glue_of_height_le_good (σ i) false
        (pieceJets (piece i false)) hz.2 hF
      change (σ i).glue true (pieceJets (piece i true)) z =
        (σ i).glue false (pieceJets (piece i false)) z
      rw [hvalT, hvalF]
      show (pieceJets (piece i true) C.firstBand) z =
        (pieceJets (piece i false) C.firstBand) z
      unfold pieceJets
      rw [dite_eq_left hroot_le, dite_eq_left hroot_le]
      rw [aligned i true hroot_le z hzT, aligned i false hroot_le z hzF]
      unfold Hilbert16.PackageProofs.TerminalIsolation.rootCouplingFactor
      simp only [BandDetermination.scale, root_logarithms_eq (S.evaluation i) hzT hzF]
    rate_overlap := by
      intro i l hl z hz
      obtain ⟨hT, hF, hzT, hzF⟩ := both_signedHeights_le_good hz
      have hrateT := stateSeams_glue_of_height_le_good (σ i) true
        (fun j => ((S.family.test i).geometry.determination true j).scale l) hz.1 hT
      have hrateF := stateSeams_glue_of_height_le_good (σ i) false
        (fun j => ((S.family.test i).geometry.determination false j).scale l) hz.2 hF
      change (σ i).glue true
          (fun j => ((S.family.test i).geometry.determination true j).scale l) z =
        (σ i).glue false
          (fun j => ((S.family.test i).geometry.determination false j).scale l) z
      rw [hrateT, hrateF]
      exact congrArg Complex.exp (root_logarithms_eq (S.evaluation i) hzT hzF l)
    central_overlap := fun _hp i l _hl z hz => root_logarithms_eq (S.evaluation i) hz.1 hz.2 l
    source_owned := fun i sign q z hband _hz hnz =>
      (Src i sign).source_stops_at_join q z hnz hband
    cutoffLoss := L
    join_cutoff_smooth := by
      intro i sign j hj z hz
      have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
      have hopen := (inner_collar_isOpen (S.family.test i).geometry sign j hjnext).mem_nhds hz
      have hsmooth_cutoff := ((σ i).rule sign j hj).smooth.contDiffAt hopen
      exact hsmooth_cutoff.of_le (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    join_cutoff_loss := by
      intro i sign j hj z hz hreadyU direction hdir
      have hreadyPacket := far.packet_ready i z.re hreadyU
      have hbound := (σ i).loss_bound sign j hj z hz hreadyPacket direction hdir
      rw [hσ i] at hbound
      exact hbound
    clock_comparison := by
      obtain ⟨t, ht, hexpr'⟩ := S.family.logarithm_comparisons ⟨m - 1, by have hp := p.isLt; omega⟩
      exact ⟨t, ht, hexpr'⟩
    gap_comparisons := fun j l hjl => S.family.gap_comparisons j l hjl
    forward_ready := fun _hp H hgate =>
      CoupledQuantitativeControl.forward_ready_of_clock_split S.family S.forward S.clock_split H hgate
  }, rfl⟩

#print axioms exists_uniform_inner_inputs_at_bounds

end Hilbert16.CleanRoom
