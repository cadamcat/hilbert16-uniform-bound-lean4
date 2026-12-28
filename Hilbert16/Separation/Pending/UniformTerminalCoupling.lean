import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.PieceCentral
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.CoupledFamilyAssembly
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.CoupledPieceCentral
import Hilbert16.Separation.Pending.CoupledPieceEvaluation
import Hilbert16.Separation.Pending.CoupledPieceSmooth
import Hilbert16.Separation.Pending.GatedThresholdAbove
import Hilbert16.Separation.Pending.GlueSourcesAtOfParts
import Hilbert16.Separation.Pending.InnerProxiesExist
import Hilbert16.Separation.Pending.RaisedBounds
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.UniformCollarWidths
import Hilbert16.Separation.Pending.UniformGoodSlope
import Hilbert16.Separation.Pending.UniformInnerInputs
import Hilbert16.Separation.Pending.UniformPieceSources
import Hilbert16.Separation.Pending.UniformSeamJoinSources
import Hilbert16.Separation.Pending.UniformSeams
import Hilbert16.Separation.Pending.UniformTerminalFacts
import Hilbert16.Separation.Pending.UniformTerminalOldJoins
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-!
# The family-level recoupling at the last band on the terminal successor family

On the terminal successor family, the coupled packets of all members at the last band (fresh seam
cutoffs at every join; all joins are old) have common source and join constants, and the family has
one quantitative control over `ℕ`. The coupling uses the family bounds raised to one gated threshold
above all family-level inputs.
Source: 03-separation.tex:106–112,270–294,435–500,1118–1147,1226–1238,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The family-level recoupling at the last band on the terminal successor family.
Source: 03-separation.tex:106–112,270–294,435–500,1118–1147,1226–1238,1336–1427. -/
theorem exists_uniform_terminal_coupling (D : PacketData C) {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (a : ℝ)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    (hrefines : (terminalRequestAt C P.request (packetLastBand C) ell a P.request.ordinary).Refines R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = P.request.retainedJoins)
    (exact : S.Exact) (floor : S.StartFloor) {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S)
    (hexpr : ExpressionsKept P.source.family S.family)
    (phase : UniformHorizontalPhase S.family) :
    ∃ G : CoupledFamily S.family S.evaluation (packetLastBand C) ell,
      Nonempty (CoupledQuantitativeControl G) := by
  let last : Fin m := packetLastBand C
  rcases uniform_terminal_request_facts P a S hrefines hext hjoins with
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
  obtain ⟨Hσ, hgateσ, L, hσ⟩ :=
    exists_uniform_seams S last (uniform_good_slope S phase) (exists_uniform_collar_widths S)
  obtain ⟨H_o, hgate_o, K_o, c_o, hK_o, hc_o, h_old⟩ :=
    exists_uniform_terminal_old_joins P S hrel hexpr hraw piece
  obtain ⟨H_s, hgate_s, N, c_s, K_s, hc_s, hK_s, h_piece_sources⟩ :=
    exists_uniform_piece_sources S.bounds last ell hraw hzeroth hnorm
  obtain ⟨H_j, hgate_j, c_j, K_j, hc_j, hK_j, h_join_sources⟩ :=
    exists_uniform_seam_join_sources S.family L K_o c_o hK_o hc_o

  obtain ⟨H₁, hgate₁, h₁σ, h₁o⟩ :=
    exists_gated_threshold_above S.family hgateσ hgate_o
  obtain ⟨H₂, hgate₂, h₂₁, h₂s⟩ :=
    exists_gated_threshold_above S.family hgate₁ hgate_s
  obtain ⟨H₃, hgate₃, h₃₂, h₃j⟩ :=
    exists_gated_threshold_above S.family hgate₂ hgate_j
  obtain ⟨B', hgateB, hBbase, hBH₃⟩ := exists_raised_bounds S.bounds hgate₃

  have hHσ : ThresholdAbove S.family B'.threshold Hσ := by
    intro q u hu
    exact h₁σ q u (h₂₁ q u (h₃₂ q u (hBH₃ q u hu)))
  have hHo : ThresholdAbove S.family B'.threshold H_o := by
    intro q u hu
    exact h₁o q u (h₂₁ q u (h₃₂ q u (hBH₃ q u hu)))
  have hHs : ThresholdAbove S.family B'.threshold H_s := by
    intro q u hu
    exact h₂s q u (h₃₂ q u (hBH₃ q u hu))
  have hHj : ThresholdAbove S.family B'.threshold H_j := by
    intro q u hu
    exact h₃j q u (hBH₃ q u hu)
  obtain ⟨σ, hσ_loss⟩ := hσ B'.threshold hHσ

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
      h_old B'.threshold hHo q sign j hj z hz hu.2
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

  -- the anchor clock and the anchor offset of the successor family, from the prefix family
  have hclock' : ∃ t ∈ S.family.threshold.comparisons,
      t.1 = RateExpression.sinceAnchor := by
    obtain ⟨t, ht, hteq⟩ := P.clock
    obtain ⟨t', ht', htt'⟩ := hexpr t ht
    exact ⟨t', ht', htt'.symm.trans hteq⟩
  have hoffset' : ∃ M : ℝ, ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M := by
    obtain ⟨M, hM⟩ := P.anchor_offset
    refine ⟨M + shift, fun q => ?_⟩
    rcases hrel q with ⟨hpath, hanchor, _, _⟩
    rcases hpath with ⟨_, _, _, _, hpathAnchor, _⟩
    rw [hanchor, ← hpathAnchor]
    linarith [hM q]
  have hInputs : Nonempty (InnerProxyInputs G) := by
    exact exists_uniform_inner_inputs S floor B' L σ hσ_loss hdominance piece hsmooth hcentral hdomain
      (fun q sign hr _ hz => Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces_root_jet
        (S.evaluation q) ell (input q) sign hr hz) J Src
      (m * N + m) c K hc hK hSrcCount hSrcWithin
      (fun q sign => hKoK) (fun q sign => hc_co)
      hraw hjoins_lt hnorm hzeroth hfirst htaylor (fun _ => hwindow) hleading hclock' hoffset'
  rcases hInputs with ⟨I⟩
  refine ⟨G, ⟨CoupledQuantitativeControl.ofInputs I (fun hp =>
    Classical.choice (exists_coupled_inner_proxies G I hp))⟩⟩

end Hilbert16.Separation
