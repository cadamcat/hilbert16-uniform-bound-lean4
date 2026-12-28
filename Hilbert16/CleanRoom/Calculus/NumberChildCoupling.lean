import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberCouplingSources
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberNewJoinError
import Hilbert16.CleanRoom.Calculus.NumberOldJoinErrors
import Hilbert16.CleanRoom.Calculus.PositiveCappedChildStep
import Hilbert16.CleanRoom.Calculus.TerminalChildCouplingCut
import Hilbert16.PackageProofs.TerminalIsolation.PieceCentral
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.CoupledFamilyAssembly
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.CoupledPieceEvaluation
import Hilbert16.Separation.Pending.GatedThresholdAbove
import Hilbert16.Separation.Pending.GlueSourcesAtOfParts
import Hilbert16.Separation.Pending.InnerProxiesExist
import Hilbert16.Separation.Pending.RaisedBounds
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.UniformChildFacts
import Hilbert16.Separation.Pending.UniformCollarWidths
import Hilbert16.Separation.Pending.UniformGoodSlope
import Hilbert16.Separation.Pending.UniformInnerInputs
import Hilbert16.Separation.Pending.UniformSeamJoinSources
import Hilbert16.Separation.Pending.UniformSeams
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The coupling of the next prefix family at a displayed precision

As `exists_uniform_child_coupling`, with the source precision of the coupled family displayed:
`childCouplingRate σ ρs ρj ι`, a number of the source precision `σ` of the coupling of the prefix family, the source
and join precisions `ρs`, `ρj` of the bounds of the successor family and the precision `ι` of the isolation estimate
(`isolationRate`). Source: `03-separation.tex:1065–1116,1211–1287,1336–1427`. -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The family-level coupling at level `p + 1` on the successor family at the common child request, with its source
precision `childCouplingRate σ ρs ρj ι`.
Source: 03-separation.tex:270–294,321–433,1065–1111,1336–1427. -/
theorem exists_uniform_child_coupling_explicit (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : UniformEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    (hrefines : (childRequestAt C P.request p ell a ε hε).Refines R'')
    (hext : LaterRequestExtension P.request R'')
    (hjoins : R''.retainedJoins = insert p P.request.retainedJoins)
    (exact : S'.Exact) (floor : S'.StartFloor) {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S')
    (hexpr : ExpressionsKept P.source.family S'.family)
    (phase : UniformHorizontalPhase S'.family)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ G : CoupledFamily S'.family S'.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a),
      Nonempty (CoupledQuantitativeControl G) ∧
      G.sourcePrecision = childCouplingRate P.coupling.coupled.sourcePrecision S'.bounds.sourcePrecision
        S'.bounds.joinPrecision (isolationRate a (S'.geometry.epsilon p) δ κ) := by
  classical
  let p' : Fin m := ⟨p.val + 1, hp⟩
  let ell' : Space m := Function.update ell p a
  rcases uniform_child_request_facts P a ε hε hp S' hrefines hext hjoins with
    ⟨hraw, hjoins_lt, hnorm, hzeroth, hfirst, htaylor, hwindow, hleading,
      hdominance, _hno_later⟩

  let input : ∀ q sign (j : Fin m), j ≤ p' →
      FormulaEvaluation (S'.evaluation q) (coupledFormula sign j p' ell')
        (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell' j⟩) :=
    fun q sign j hj => Classical.choice
      (exists_coupled_piece_evaluation (S'.evaluation q) sign j p' ell' (hraw sign j hj))
  let piece := fun q =>
    Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces (S'.evaluation q) ell' (input q)
  obtain ⟨Hσ, hgateσ, L, hσ⟩ :=
    exists_uniform_seams S' p' (uniform_good_slope S' phase) (exists_uniform_collar_widths S')
  obtain ⟨H_o, hgate_o, K_o, c_o, hK_o, hc_o, h_o_eq, h_old⟩ :=
    exists_uniform_old_join_errors_explicit P a hp S' hrel hexpr hraw piece
  obtain ⟨H_n, hgate_n, K_n, c_n, hK_n, hc_n, h_n_eq, h_new⟩ :=
    exists_uniform_new_join_error_at P a hp U ε hε hsmall S' hrefines hshift hrel hexpr δ hδ hδtree κ hκ hκU
  let K_J : ℝ := max K_o K_n
  let β : ℝ := min c_o c_n
  have hK_J : 0 < K_J := by
    exact lt_of_lt_of_le hK_o (le_max_left _ _)
  have hβ : 0 < β := lt_min hc_o hc_n
  obtain ⟨H_s, hgate_s, N, c_s, K_s, hc_s, hK_s, h_s_eq, h_piece_sources⟩ :=
    exists_uniform_piece_sources_explicit S'.bounds p' ell' hraw hzeroth hnorm
  obtain ⟨H_j, hgate_j, c_j, K_j, hc_j, hK_j, h_j_eq, h_join_sources⟩ :=
    exists_uniform_seam_join_sources_explicit S'.family L K_J β hK_J hβ

  obtain ⟨H₁, hgate₁, h₁σ, h₁o⟩ :=
    exists_gated_threshold_above S'.family hgateσ hgate_o
  obtain ⟨H₂, hgate₂, h₂₁, h₂n⟩ :=
    exists_gated_threshold_above S'.family hgate₁ hgate_n
  obtain ⟨H₃, hgate₃, h₃₂, h₃s⟩ :=
    exists_gated_threshold_above S'.family hgate₂ hgate_s
  obtain ⟨H₄, hgate₄, h₄₃, h₄j⟩ :=
    exists_gated_threshold_above S'.family hgate₃ hgate_j
  obtain ⟨B', hgateB, hBbase, hBH₄⟩ := exists_raised_bounds S'.bounds hgate₄

  have hHσ : ThresholdAbove S'.family B'.threshold Hσ := by
    intro q u hu
    exact h₁σ q u (h₂₁ q u (h₃₂ q u (h₄₃ q u (hBH₄ q u hu))))
  have hHo : ThresholdAbove S'.family B'.threshold H_o := by
    intro q u hu
    exact h₁o q u (h₂₁ q u (h₃₂ q u (h₄₃ q u (hBH₄ q u hu))))
  have hHn : ThresholdAbove S'.family B'.threshold H_n := by
    intro q u hu
    exact h₂n q u (h₃₂ q u (h₄₃ q u (hBH₄ q u hu)))
  have hHs : ThresholdAbove S'.family B'.threshold H_s := by
    intro q u hu
    exact h₃s q u (h₄₃ q u (hBH₄ q u hu))
  have hHj : ThresholdAbove S'.family B'.threshold H_j := by
    intro q u hu
    exact h₄j q u (hBH₄ q u hu)
  obtain ⟨σ, hσ_loss⟩ := hσ B'.threshold hHσ

  have hdomain : ∀ q sign (j : Fin m), j ≤ p' →
      ∀ z ∈ (S'.family.test q).admittedRegion B'.threshold sign j .band,
      (j < p' → signedHeight sign z < ((S'.family.test q).geometry.room sign j).good z.re +
        ((S'.family.test q).geometry.room sign j).collarWidth z.re) →
      z ∈ (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell' j⟩ :=
    fun q sign j hj z hz _ => (B'.coverage q z hz.2).1 sign _
      (Or.inl ⟨j, _, rfl, hraw sign j hj, hz.1⟩)
  have hsmooth : ∀ q sign j (hj : j ≤ p'),
      ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
        (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell' j⟩) := by
    intro q sign j hj
    exact Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn (S'.evaluation q) sign j p' ell' (piece q sign j hj)
  have hroot : C.firstBand ≤ p' := by
    change C.firstBand.val ≤ p'.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  have hcentral : ∀ q sign (hr : C.firstBand ≤ p'),
      AnalyticOnNhd ℂ ((piece q sign C.firstBand hr).jet [])
        (((S'.family.test q).geometry.room sign C.firstBand).domain ∩
          (S'.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients ell' C.firstBand⟩) := by
    intro q sign hr
    exact Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_root_analytic (S'.evaluation q) sign p' ell'
      (piece q sign C.firstBand hr)

  have hPieces : ∀ q sign j (hj : j ≤ p'),
      ∃ X : PieceSourcesAt (S'.evaluation q) B'.threshold sign j
        ((piece q sign j hj).jet []),
        X.count ≤ N ∧ ∀ i, sourceWithin (X.source i) c_s K_s := by
    intro q sign j hj
    exact h_piece_sources B'.threshold hHs hBbase q sign j hj (piece q sign j hj)
  choose Psrc hPcount hPwithin using hPieces

  let J : ∀ q sign, PieceJoinErrors (piece q sign) B'.threshold := fun q sign => {
    joinConstant := K_J
    joinConstant_positive := hK_J
    joinPrecision := β
    joinPrecision_positive := hβ
    join_error := by
      intro j hj z hz hready
      have hcost : 0 ≤ (S'.family.test q).path.joinCost j z.re :=
        div_nonneg (Real.exp_pos _).le
          ((S'.family.test q).geometry.rates_positive sign j z.re hz.1.1).le
      by_cases hjnew : j.val = p.val
      · have hjp : j = p := Fin.ext hjnew
        subst j
        have hbound := h_new B'.threshold hHn q sign (piece q sign) z hz hready
        have hprec : β * (S'.family.test q).path.joinCost p z.re ≤
            c_n * (S'.family.test q).path.joinCost p z.re :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hcost
        have hneg : -c_n * (S'.family.test q).path.joinCost p z.re ≤
            -β * (S'.family.test q).path.joinCost p z.re := by
          nlinarith
        have hexp : Real.exp (-c_n * (S'.family.test q).path.joinCost p z.re) ≤
            Real.exp (-β * (S'.family.test q).path.joinCost p z.re) :=
          Real.exp_le_exp.mpr hneg
        have hfactor : K_n * Real.exp (-c_n * (S'.family.test q).path.joinCost p z.re) ≤
            K_J * Real.exp (-β * (S'.family.test q).path.joinCost p z.re) :=
          mul_le_mul (le_max_right _ _) hexp (Real.exp_pos _).le hK_J.le
        exact hbound.trans hfactor
      · have hjold : j < p := by
          change j.val < p.val
          have hj' : j.val < p.val + 1 := by
            change j.val < p'.val at hj
            dsimp [p'] at hj
            exact hj
          omega
        have hbound := h_old B'.threshold hHo q sign j hjold z hz hready.2
        have hprec : β * (S'.family.test q).path.joinCost j z.re ≤
            c_o * (S'.family.test q).path.joinCost j z.re :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hcost
        have hneg : -c_o * (S'.family.test q).path.joinCost j z.re ≤
            -β * (S'.family.test q).path.joinCost j z.re := by
          nlinarith
        have hexp : Real.exp (-c_o * (S'.family.test q).path.joinCost j z.re) ≤
            Real.exp (-β * (S'.family.test q).path.joinCost j z.re) :=
          Real.exp_le_exp.mpr hneg
        have hfactor : K_o * Real.exp (-c_o * (S'.family.test q).path.joinCost j z.re) ≤
            K_J * Real.exp (-β * (S'.family.test q).path.joinCost j z.re) :=
          mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le hK_J.le
        exact hbound.trans hfactor
  }

  have hQexists : ∀ q sign j (hj : j < p'),
      ∃ X : SeamJoinSourceAt (S'.evaluation q) sign (σ q)
        ((piece q sign j hj.le).jet [])
        ((piece q sign ⟨j.val + 1,
          lt_of_le_of_lt (Nat.succ_le_of_lt hj) p'.isLt⟩
          (by change j.val + 1 ≤ p'.val; exact Nat.succ_le_of_lt hj)).jet []) j hj,
        sourceWithin X.source c_j K_j := by
    intro q sign j hj
    exact h_join_sources B'.threshold hHj q (S'.evaluation q) sign (σ q) (hσ_loss q)
      (piece q sign) (J q sign) le_rfl le_rfl j hj
  choose Q hQwithin using hQexists

  let c : ℝ := min (min c_s c_j) β
  let K : ℝ := max (max K_s K_j) K_J
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (lt_min hc_s hc_j) hβ
  have hK : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le hK_s ((le_max_left _ _).trans (le_max_left _ _))
  have hc_cs : c ≤ c_s := by
    dsimp [c]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hc_cj : c ≤ c_j := by
    dsimp [c]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hc_β : c ≤ β := by
    dsimp [c]
    exact min_le_right _ _
  have hKsK : K_s ≤ K := by
    dsimp [K]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hKjK : K_j ≤ K := by
    dsimp [K]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hKJK : K_J ≤ K := by
    dsimp [K]
    exact le_max_right _ _

  have hGlue : ∀ q sign, ∃ X : GlueSources (S'.evaluation q) sign p' B'.threshold
        ((σ q).glue sign (pieceJets (piece q sign))),
      X.sourceCount ≤ m * N + m ∧ ∀ i, sourceWithin (X.source i) c K := by
    intro q sign
    have hcount : ∀ j (hj : j ≤ p'), (Psrc q sign j hj).count ≤ N :=
      fun j hj => hPcount q sign j hj
    have hP : ∀ j (hj : j ≤ p') (i : Fin (Psrc q sign j hj).count),
        sourceWithin ((Psrc q sign j hj).source i) c K := by
      intro j hj i
      rcases hPwithin q sign j hj i with ⟨hprec, hpref, hcost⟩
      exact ⟨hc_cs.trans hprec, hpref.trans hKsK, hc_cs.trans hcost⟩
    have hQ : ∀ j (hj : j < p'), sourceWithin (Q q sign j hj).source c K := by
      intro j hj
      rcases hQwithin q sign j hj with ⟨hprec, hpref, hcost⟩
      exact ⟨hc_cj.trans hprec, hpref.trans hKjK, hc_cj.trans hcost⟩
    obtain ⟨X, hcountX, hsrcX⟩ := glueSourcesAt_of_parts sign (σ q) (piece q sign) (hdomain q sign)
      (Psrc q sign) (Q q sign) (N := N) (c := c) (K := K) hcount hP hQ
    exact ⟨X, hcountX, hsrcX⟩
  let Src : ∀ q sign, GlueSources (S'.evaluation q) sign p' B'.threshold
      ((σ q).glue sign (pieceJets (piece q sign))) := fun q sign => Classical.choose (hGlue q sign)
  have hGlueSpec q sign := Classical.choose_spec (hGlue q sign)
  have hSrcCount : ∀ q sign, (Src q sign).sourceCount ≤ m * N + m :=
    fun q sign => (hGlueSpec q sign).1
  have hSrcWithin : ∀ q sign i, sourceWithin ((Src q sign).source i) c K :=
    fun q sign i => (hGlueSpec q sign).2 i

  let packet : ∀ q sign, CoupledPacket (S'.evaluation q) sign p' ell' B'.threshold :=
    fun q sign => coupledPacketOfSeams (σ q) (hdominance q) (piece q sign) (hdomain q sign) (hsmooth q sign)
      (hcentral q sign) (J q sign) (Src q sign)
  let G : CoupledFamily S'.family S'.evaluation p' ell' :=
    coupledFamilyOfPackets B' packet (m * N + m) c K hc hK hSrcCount
      (fun q sign i => (hSrcWithin q sign i).1)
      (fun q sign i => (hSrcWithin q sign i).2.1)
      (fun q sign i => (hSrcWithin q sign i).2.2)
      (fun q sign => hc_β) (fun q sign => hKJK)

  -- the anchor clock and the anchor offset of the successor family, from the prefix family
  have hclock' : ∃ t ∈ S'.family.threshold.comparisons,
      t.1 = RateExpression.sinceAnchor := by
    obtain ⟨t, ht, hteq⟩ := P.clock
    obtain ⟨t', ht', htt'⟩ := hexpr t ht
    exact ⟨t', ht', htt'.symm.trans hteq⟩
  have hoffset' : ∃ M : ℝ, ∀ q,
      (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + M := by
    obtain ⟨M, hM⟩ := P.anchor_offset
    refine ⟨M + shift, fun q => ?_⟩
    rcases hrel q with ⟨hpath, hanchor, _, _⟩
    rcases hpath with ⟨_, _, _, _, hpathAnchor, _⟩
    rw [hanchor, ← hpathAnchor]
    linarith [hM q]
  have hInputs : Nonempty (InnerProxyInputs G) := by
    exact exists_uniform_inner_inputs S' floor B' L σ hσ_loss hdominance piece hsmooth hcentral hdomain
      (fun q sign hr _ hz => Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces_root_jet
        (S'.evaluation q) ell' (input q) sign hr hz) J Src
      (m * N + m) c K hc hK hSrcCount hSrcWithin
      (fun q sign => hKJK) (fun q sign => hc_β)
      hraw hjoins_lt hnorm hzeroth hfirst htaylor (fun _ => hwindow) hleading hclock' hoffset'
  rcases hInputs with ⟨I⟩
  have hp'pos : 0 < p'.val := by
    dsimp [p']
    omega
  refine ⟨G, ⟨CoupledQuantitativeControl.ofInputs I (fun hp'pos =>
    Classical.choice (exists_coupled_inner_proxies G I hp'pos))⟩, ?_⟩
  unfold childCouplingRate
  show min (min c_s c_j) (min c_o c_n) = _
  rw [h_s_eq, h_j_eq]
  show min (min (S'.bounds.sourcePrecision / 2) (min (min c_o c_n / 2) 1)) (min c_o c_n) = _
  rw [h_o_eq, h_n_eq]

#print axioms exists_uniform_child_coupling_explicit

end Hilbert16.CleanRoom
