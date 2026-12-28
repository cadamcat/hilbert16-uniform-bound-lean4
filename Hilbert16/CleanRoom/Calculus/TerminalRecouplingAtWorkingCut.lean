import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalInheritedJoinCut
import Hilbert16.CleanRoom.Calculus.TerminalInnerInputsClock
import Hilbert16.CleanRoom.Calculus.TerminalPieceSourcesClock
import Hilbert16.CleanRoom.Calculus.TerminalSeamSourcesClock
import Hilbert16.CleanRoom.Calculus.TerminalSeamsClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.PackageProofs.TerminalIsolation.PieceCentral
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.PackageProofs.TerminalIsolation.RaisedBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.CoupledFamilyAssembly
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.CoupledPieceEvaluation
import Hilbert16.Separation.Pending.GlueSourcesAtOfParts
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.UniformCollarWidths
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # Terminal recoupling on the selected working windows
Source: `03-separation.tex:91–112,270–294,435–500,1118–1147,1335–1392`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The request facts of the terminal successor family.
Source: 03-separation.tex:270–294,1118–1147,1226–1238. -/
theorem terminal_working_request_facts {D : PacketData C} {ell : Space m}
    (P : TerminalWorkingPrefix D (packetLastBand C) ell) (a : ℝ)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    (hrefines : (terminalRequestAt C P.request (packetLastBand C) ell a P.request.ordinary).Refines
      R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = P.request.retainedJoins) :
    (∀ sign (j : Fin m), j ≤ packetLastBand C →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R''.labels) ∧
    (∀ j, j < packetLastBand C → j ∈ R''.retainedJoins) ∧
    (∀ j : Fin m, j ≤ packetLastBand C → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R''.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum =
          if j ≤ l ∧ l < packetLastBand C then ell l else 0) ∧
    [] ∈ R''.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R''.derivatives) ∧
    2 ≤ R''.taylorOrder ∧ 2 ≤ R''.collarWindowConstant ∧
    RootTargets.leadingSideWeight F ≤ R''.minimumSideWeight ∧
    (∀ q, 2 + (∑ j, |ell j|) ≤ (S.family.test q).geometry.sideWeight) ∧
    (∀ j ∈ R''.retainedJoins, j < packetLastBand C) := by
  rcases hrefines with ⟨h_labels, _, h_derivs, _, h_weight, _, _, h_norm, _, h_taylor, _, _, _⟩
  rcases hext with ⟨_, _, _, _, h_collar, _⟩
  have h_P_req : (D.pathSupply.state (P.member 0).history).request = P.request := by
    rw [P.coupling.history 0, P.source.request 0]
  have h_no_later : ∀ j ∈ P.request.retainedJoins, j < packetLastBand C := by
    intro j hj
    have hj' : j ∈ (D.pathSupply.state (P.member 0).history).request.retainedJoins := by
      rw [h_P_req]
      exact hj
    exact (P.member 0).no_later_joins j hj'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j hj
    exact h_labels (P.coupling.control.raw_labels sign j hj)
  · intro j hj
    rw [hjoins]
    exact P.coupling.control.retained_joins j hj
  · intro j hj
    rcases P.coupling.control.normalizations j hj with ⟨rs, hrs_in, hrs_sum⟩
    exact ⟨rs, fun r hr => ⟨h_norm (hrs_in r hr).1, (hrs_in r hr).2⟩, hrs_sum⟩
  · exact h_derivs P.coupling.control.zeroth
  · intro slot
    exact h_derivs (P.coupling.control.first slot)
  · exact le_trans (le_max_right _ _) h_taylor
  · exact le_trans P.window h_collar
  · exact (le_max_left (Hilbert16.RootTargets.leadingSideWeight F) _).trans
      ((le_max_right P.request.minimumSideWeight _).trans h_weight)
  · intro q
    have h_ell : 2 + (∑ j, |ell j|) ≤ R''.minimumSideWeight :=
      (le_max_right (Hilbert16.RootTargets.leadingSideWeight F) _).trans
        ((le_max_right P.request.minimumSideWeight _).trans h_weight)
    exact h_ell.trans (S.family.test q).side_weight_guard
  · intro j hj
    rw [hjoins] at hj
    exact h_no_later j hj

/-- One explicit clock bound serves the terminal coupling before the proxy correction. -/
theorem exists_terminal_inputs_recoupled_atWorkingCut (D : PacketData C) {ell : Space m}
    (P : TerminalWorkingPrefix D (packetLastBand C) ell) (a : ℝ)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    (hrefines : (terminalRequestAt C P.request (packetLastBand C) ell a P.request.ordinary).Refines R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = P.request.retainedJoins)
    {shift : ℝ} (hrel : P.source.Successor shift S)
    (hexpr : ExpressionsKept P.source.family S.family)
    (phase : UniformGoodContourPhase S.family)
    (rooms : ∀ q sign j, ((S.family.test q).geometry.room sign j).domain ⊆
      ((P.source.family.test q).geometry.room sign j).domain)
    {vOld vNew vOwn : ℝ}
    (oldClock : ClockValuesAtMost P.coupling.control.far.threshold vOld)
    (newClock : ClockValuesAtMost S.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S.family.threshold vOwn)
    (losses : NumericalSourceLossesOn S.evaluation S.bounds) :
    ∃ (G : CoupledFamily S.family S.evaluation (packetLastBand C) ell) (I : InnerProxyInputs G),
      let cap := max (max vOld vNew) vOwn
      ClockValuesAtMost I.far.threshold cap ∧ ClockValuesAtMost G.bounds.threshold cap := by
  let last : Fin m := packetLastBand C
  rcases terminal_working_request_facts P a S hrefines hext hjoins with
    ⟨hraw, hjoins_lt, hnorm, hzeroth, hfirst, htaylor, hwindow, hleading,
      hdominance, _hno_later⟩

  let input : ∀ q sign (j : Fin m), j ≤ last →
      FormulaEvaluation (S.evaluation q) (coupledFormula sign j last ell)
        (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :=
    fun q sign j hj => Classical.choice
      (exists_coupled_piece_evaluation (S.evaluation q) sign j last ell (hraw sign j hj))
  let piece := fun q =>
    Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces (S.evaluation q) ell (input q)
  obtain ⟨Hσ, gateσ, withinσ, L, seams⟩ :=
    exists_uniform_seams_clockWithin S last (uniform_good_slope_on_contours S phase) (exists_uniform_collar_widths S)
  obtain ⟨H_o, gate_o, clock_o, inherited⟩ :=
    leaf_terminal_old_join_decay_atWorkingCut P.source S P.coupling.coupled P.coupling.control shift hrel
      hexpr rooms oldClock newClock hraw piece
  obtain ⟨H_s, gate_s, clock_s, N, c_s, K_s, hc_s, hK_s, h_piece_sources⟩ :=
    exists_uniform_piece_sources_clockWithin S.bounds last ell hraw hzeroth losses newClock hnorm
  let K_o := P.coupling.coupled.commonBound
  let c_o := P.coupling.coupled.sourcePrecision
  have hK_o : 0 < K_o := P.coupling.coupled.commonBound_positive
  have hc_o : 0 < c_o := P.coupling.coupled.sourcePrecision_positive
  obtain ⟨H_j, gate_j, free_j, c_j, K_j, hc_j, hK_j, h_join_sources⟩ :=
    exists_uniform_seam_join_sources_clockFree S.family L K_o c_o hK_o hc_o
  let v := max (max vOld vNew) vOwn
  let H : RateThreshold m := ⟨H_o.comparisons ++ Hσ.comparisons ++ H_s.comparisons ++ H_j.comparisons⟩
  have gate : familyGate S.family H := by
    intro e he
    change e ∈ H_o.comparisons ++ Hσ.comparisons ++ H_s.comparisons ++ H_j.comparisons at he
    simp only [List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact gate_o e h
    · exact gateσ e h
    · exact gate_s e h
    · exact gate_j e h
  have v_b : vNew ≤ v := (le_max_right _ _).trans (le_max_left _ _)
  have clock_H : ClockValuesAtMost H v := by
    have seamsClock := clockValuesAtMost_of_clockWithin ownClock withinσ
    intro e he hc
    change e ∈ H_o.comparisons ++ Hσ.comparisons ++ H_s.comparisons ++ H_j.comparisons at he
    simp only [List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · exact (clock_o e h hc).trans (le_max_left _ _)
    · exact (seamsClock e h hc).trans (le_max_right _ _)
    · exact (clock_s e h hc).trans v_b
    · exact clockValuesAtMost_of_clockFree free_j v e h hc
  let B' := Hilbert16.PackageProofs.TerminalIsolation.raisedBounds S.bounds gate
  have clock_B : ClockValuesAtMost B'.threshold v := by
    change ClockValuesAtMost ⟨S.bounds.threshold.comparisons ++ H.comparisons⟩ v
    simpa only [max_self] using clockValuesAtMost_append (newClock.mono v_b) clock_H
  have hBbase : ThresholdAbove S.family B'.threshold S.bounds.threshold :=
    fun _ _ ready e he => ready e (List.mem_append_left _ he)
  have hBH : ThresholdAbove S.family B'.threshold H :=
    fun _ _ ready e he => ready e (List.mem_append_right _ he)
  have hHo : ThresholdAbove S.family B'.threshold H_o :=
    fun q u ready e he => hBH q u ready e
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have hHσ : ThresholdAbove S.family B'.threshold Hσ :=
    fun q u ready e he => hBH q u ready e
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have hHs : ThresholdAbove S.family B'.threshold H_s :=
    fun q u ready e he => hBH q u ready e (List.mem_append_left _ (List.mem_append_right _ he))
  have hHj : ThresholdAbove S.family B'.threshold H_j :=
    fun q u ready e he => hBH q u ready e (List.mem_append_right _ he)
  obtain ⟨σ, hσ_loss⟩ := seams B'.threshold hHσ

  have hdomain : ∀ q sign (j : Fin m), j ≤ last →
      ∀ z ∈ (S.family.test q).admittedRegion B'.threshold sign j .band,
      (j < last → signedHeight sign z < ((S.family.test q).geometry.room sign j).good z.re +
        ((S.family.test q).geometry.room sign j).collarWidth z.re) →
      z ∈ (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
    fun q sign j hj z hz _ => (B'.coverage q z hz.2).1 sign _
      (Or.inl ⟨j, _, rfl, hraw sign j hj, hz.1⟩)
  have hsmooth : ∀ q sign j (hj : j ≤ last),
      ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
        (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) := by
    intro q sign j hj
    exact Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn (S.evaluation q) sign j last ell (piece q sign j hj)
  have hroot : C.firstBand ≤ last := by
    change C.firstBand.val ≤ last.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  have hcentral : ∀ q sign (hr : C.firstBand ≤ last),
      AnalyticOnNhd ℂ ((piece q sign C.firstBand hr).jet [])
        (((S.family.test q).geometry.room sign C.firstBand).domain ∩
          (S.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩) := by
    intro q sign hr
    exact Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_root_analytic (S.evaluation q) sign last ell (piece q sign C.firstBand hr)

  have hPieces : ∀ q sign j (hj : j ≤ last),
      ∃ X : PieceSourcesAt (S.evaluation q) B'.threshold sign j
        ((piece q sign j hj).jet []),
        X.count ≤ N ∧ ∀ i, sourceWithin (X.source i) c_s K_s := by
    intro q sign j hj
    exact h_piece_sources B'.threshold hHs hBbase q sign j hj (piece q sign j hj)
  choose Psrc hPcount hPwithin using hPieces

  let J : ∀ q sign, PieceJoinErrors (piece q sign) B'.threshold := fun q sign => {
    joinConstant := K_o
    joinConstant_positive := hK_o
    joinPrecision := c_o
    joinPrecision_positive := hc_o
    join_error := fun j hj z hz hu =>
      inherited q sign j hj z hz (hHo q z.re hu.2)
  }

  have hQexists : ∀ q sign j (hj : j < last),
      ∃ X : SeamJoinSourceAt (S.evaluation q) sign (σ q)
        ((piece q sign j hj.le).jet [])
        ((piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) last.isLt⟩
          (by change j.val + 1 ≤ last.val; exact Nat.succ_le_of_lt hj)).jet []) j hj,
        sourceWithin X.source c_j K_j := by
    intro q sign j hj
    exact h_join_sources B'.threshold hHj q (S.evaluation q) sign (σ q) (hσ_loss q)
      (piece q sign) (J q sign) le_rfl le_rfl j hj
  choose Q hQwithin using hQexists

  let c : ℝ := min (min c_s c_j) c_o
  let K : ℝ := max (max K_s K_j) K_o
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (lt_min hc_s hc_j) hc_o
  have hK : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le hK_s ((le_max_left _ _).trans (le_max_left _ _))
  have hc_cs : c ≤ c_s := by
    dsimp [c]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hc_cj : c ≤ c_j := by
    dsimp [c]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hc_co : c ≤ c_o := by
    dsimp [c]
    exact min_le_right _ _
  have hKsK : K_s ≤ K := by
    dsimp [K]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hKjK : K_j ≤ K := by
    dsimp [K]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hKoK : K_o ≤ K := by
    dsimp [K]
    exact le_max_right _ _

  have hGlue : ∀ q sign, ∃ X : GlueSources (S.evaluation q) sign last B'.threshold
        ((σ q).glue sign (pieceJets (piece q sign))),
      X.sourceCount ≤ m * N + m ∧ ∀ i, sourceWithin (X.source i) c K := by
    intro q sign
    have hcount : ∀ j (hj : j ≤ last), (Psrc q sign j hj).count ≤ N :=
      fun j hj => hPcount q sign j hj
    have hP : ∀ j (hj : j ≤ last) (i : Fin (Psrc q sign j hj).count),
        sourceWithin ((Psrc q sign j hj).source i) c K := by
      intro j hj i
      rcases hPwithin q sign j hj i with ⟨hprec, hpref, hcost⟩
      exact ⟨hc_cs.trans hprec, hpref.trans hKsK, hc_cs.trans hcost⟩
    have hQ : ∀ j (hj : j < last), sourceWithin (Q q sign j hj).source c K := by
      intro j hj
      rcases hQwithin q sign j hj with ⟨hprec, hpref, hcost⟩
      exact ⟨hc_cj.trans hprec, hpref.trans hKjK, hc_cj.trans hcost⟩
    obtain ⟨X, hcountX, hsrcX⟩ := glueSourcesAt_of_parts sign (σ q) (piece q sign) (hdomain q sign)
      (Psrc q sign) (Q q sign) (N := N) (c := c) (K := K) hcount hP hQ
    exact ⟨X, hcountX, hsrcX⟩
  let Src : ∀ q sign, GlueSources (S.evaluation q) sign last B'.threshold
      ((σ q).glue sign (pieceJets (piece q sign))) := fun q sign => Classical.choose (hGlue q sign)
  have hGlueSpec q sign := Classical.choose_spec (hGlue q sign)
  have hSrcCount : ∀ q sign, (Src q sign).sourceCount ≤ m * N + m :=
    fun q sign => (hGlueSpec q sign).1
  have hSrcWithin : ∀ q sign i, sourceWithin ((Src q sign).source i) c K :=
    fun q sign i => (hGlueSpec q sign).2 i

  let packet : ∀ q sign, CoupledPacket (S.evaluation q) sign last ell B'.threshold :=
    fun q sign => coupledPacketOfSeams (σ q) (hdominance q) (piece q sign) (hdomain q sign) (hsmooth q sign)
      (hcentral q sign) (J q sign) (Src q sign)
  let G : CoupledFamily S.family S.evaluation last ell :=
    coupledFamilyOfPackets B' packet (m * N + m) c K hc hK hSrcCount
      (fun q sign i => (hSrcWithin q sign i).1)
      (fun q sign i => (hSrcWithin q sign i).2.1)
      (fun q sign i => (hSrcWithin q sign i).2.2)
      (fun q sign => hc_co) (fun q sign => hKoK)

  obtain ⟨I, equal⟩ := exists_uniform_inner_inputs_at_bounds S B' L σ hσ_loss hdominance
      piece hsmooth hcentral hdomain
      (fun q sign hr _ hz => Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces_root_jet
        (S.evaluation q) ell (input q) sign hr hz) J Src
      (m * N + m) c K hc hK hSrcCount hSrcWithin
      (fun q sign => hKoK) (fun q sign => hc_co)
      hraw hjoins_lt hnorm hzeroth hfirst htaylor (fun _ => hwindow) hleading
  exact ⟨G, I, equal.symm ▸ clock_B, clock_B⟩

#print axioms exists_terminal_inputs_recoupled_atWorkingCut

end Hilbert16.CleanRoom
