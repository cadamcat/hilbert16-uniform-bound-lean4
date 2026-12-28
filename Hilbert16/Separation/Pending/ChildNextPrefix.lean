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
import Hilbert16.PackageProofs.TerminalIsolation.PieceCentral
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildCollarChoice
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.InnerProxyControl
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.Pending.ChildJoinErrors
import Hilbert16.Separation.Pending.ChildRequestExtension
import Hilbert16.Separation.Pending.ChildStateFacts
import Hilbert16.Separation.Pending.CoupledFamilyChoice
import Hilbert16.Separation.Pending.CoupledPieceCentral
import Hilbert16.Separation.Pending.CoupledPieceEvaluation
import Hilbert16.Separation.Pending.CoupledPieceSmooth
import Hilbert16.Separation.Pending.GatedThresholdAbove
import Hilbert16.Separation.Pending.GlueSourcesAtOfParts
import Hilbert16.Separation.Pending.InnerProxiesExist
import Hilbert16.Separation.Pending.RaisedBounds
import Hilbert16.Separation.Pending.StateInnerInputs
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.Pending.StateSeamsExist
import Hilbert16.Separation.Pending.UniformPieceSources
import Hilbert16.Separation.Pending.UniformSeamJoinSources
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.UniformFamilies
/-!
# The child coupling on the later state

On the later state of the child request, the coupled prefix at level `p + 1`
with the coefficient `a` at index `p`: the pieces of bands `j ≤ p + 1`,
fresh seam cutoffs at every join `j ≤ p`, the glued value and rates, their
sources, the join errors (at the new join `p` the isolation estimate), and the
quantitative control with its inner proxies.
Source: 03-separation.tex:270–294, 321–433, 1065–1111.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

private lemma thresholdAbove_trans {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {H₁ H₂ H₃ : RateThreshold m}
    (h12 : ThresholdAbove A H₁ H₂) (h23 : ThresholdAbove A H₂ H₃) :
    ThresholdAbove A H₁ H₃ :=
  fun i u h => h23 i u (h12 i u h)

private lemma sourceWithin_mono {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    {s : PacketSource E sign j H} {c c' K K' : ℝ}
    (h : sourceWithin s c' K') (hc : c ≤ c') (hK : K' ≤ K) : sourceWithin s c K :=
  ⟨hc.trans h.1, h.2.1.trans hK, hc.trans h.2.2⟩

/-- The child coupling on the later state, assembled from: the request facts
(`childState_facts`), the seam cutoffs (`exists_state_seams`, which
need `horizontal_phase`), the pieces (`exists_coupled_piece_evaluation`) with their regularity, their join
errors (`exists_child_piece_join_errors`), the sources of the glued value
(`exists_state_glue_sources`), the glued packets (`coupledPacketOfSeams`) and their family
(`familyOfPackets`), the inner-proxy inputs (`exists_state_inner_inputs`) and the inner proxies
(`exists_coupled_inner_proxies`). Source: 03-separation.tex:270–294, 321–433, 1065–1111. -/
theorem exists_child_next_prefix {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) (ε : ℝ) (hε : 0 < ε)
    (hchoice : ChildCollarChoice G a earlier
      (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))) :
    ∃ next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a),
      next.history =
        V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp) := by
  let h' := V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  let S := V.state h'
  let p' : Fin m := ⟨p.val + 1, hp⟩
  let ell' := Function.update ell p a
  obtain ⟨hraw, hjoins, hnorm, hzeroth, hfirst, htaylor, hwindow, hleading, hdominance, hlater⟩ :=
    childState_facts G a ε hε hp
  obtain ⟨L, hσ⟩ := exists_state_seams V h' p'
  obtain ⟨H_J, hgate_J, K_J, β, hK_J, hβ, hJ⟩ :=
    exists_child_piece_join_errors G a earlier hp ε hε hchoice
  obtain ⟨H_s, hgate_s, N, c_s, K_s, hc_s, hK_s, hP_src⟩ :=
    exists_uniform_piece_sources S.bounds p' ell' hraw hzeroth hnorm
  obtain ⟨H_j, hgate_j, c_j, K_j, hc_j, hK_j, hQ_src⟩ :=
    exists_uniform_seam_join_sources S.family L K_J β hK_J hβ
  obtain ⟨H_Js, hgate_Js, hAbove_Js_J, hAbove_Js_s⟩ :=
    exists_gated_threshold_above S.family hgate_J hgate_s
  obtain ⟨H_star, hgate_star, hAbove_star_Js, hAbove_star_j⟩ :=
    exists_gated_threshold_above S.family hgate_Js hgate_j
  have hAbove_star_J : ThresholdAbove S.family H_star H_J :=
    thresholdAbove_trans hAbove_star_Js hAbove_Js_J
  have hAbove_star_s : ThresholdAbove S.family H_star H_s :=
    thresholdAbove_trans hAbove_star_Js hAbove_Js_s
  have hAbove_star_j : ThresholdAbove S.family H_star H_j :=
    hAbove_star_j
  obtain ⟨B', _, hAbove_B'_bounds, hAbove_B'_star⟩ :=
    exists_raised_bounds S.bounds hgate_star
  have hAbove_B'_J : ThresholdAbove S.family B'.threshold H_J :=
    thresholdAbove_trans hAbove_B'_star hAbove_star_J
  have hAbove_B'_s : ThresholdAbove S.family B'.threshold H_s :=
    thresholdAbove_trans hAbove_B'_star hAbove_star_s
  have hAbove_B'_j : ThresholdAbove S.family B'.threshold H_j :=
    thresholdAbove_trans hAbove_B'_star hAbove_star_j
  obtain ⟨σ, hσ_loss⟩ := hσ B'.threshold
  have hpiece_ex (sign : Bool) (j : Fin m) (hj : j ≤ p') :
      Nonempty (FormulaEvaluation (S.evaluation ()) (coupledFormula sign j p' ell')
        (((S.family.test ()).geometry.room sign j).domain ∩
          (S.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell' j⟩)) :=
    exists_coupled_piece_evaluation (S.evaluation ()) sign j p' ell' (hraw sign j hj)
  let input := fun sign j hj => (hpiece_ex sign j hj).some
  let piece := Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces (S.evaluation ()) ell' input
  have hdomain : ∀ sign (j : Fin m), j ≤ p' →
      ∀ z ∈ (S.family.test ()).admittedRegion B'.threshold sign j .band,
      (j < p' → signedHeight sign z < ((S.family.test ()).geometry.room sign j).good z.re +
        ((S.family.test ()).geometry.room sign j).collarWidth z.re) →
      z ∈ (S.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell' j⟩ :=
    fun sign j hj z hz _ => (B'.coverage () z hz.2).1 sign _
      (Or.inl ⟨j, prefixCoefficients ell' j, rfl, hraw sign j hj, hz.1⟩)
  have hsmooth := fun sign j hj =>
    Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn (S.evaluation ()) sign j p' ell' (piece sign j hj)
  have hcentral := fun sign (hroot : C.firstBand ≤ p') =>
    Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_root_analytic (S.evaluation ()) sign p' ell' (piece sign C.firstBand hroot)
  have hJ_sign (sign : Bool) := hJ B'.threshold hAbove_B'_J sign (piece sign)
  let J := fun sign => (hJ_sign sign).choose
  have hJK (sign : Bool) : (J sign).joinConstant ≤ K_J := (hJ_sign sign).choose_spec.1
  have hJβ (sign : Bool) : β ≤ (J sign).joinPrecision := (hJ_sign sign).choose_spec.2
  have hP_ex (sign : Bool) (j : Fin m) (hj : j ≤ p') :=
    hP_src B'.threshold hAbove_B'_s hAbove_B'_bounds () sign j hj (piece sign j hj)
  let P := fun sign j hj => (hP_ex sign j hj).choose
  have hP_count sign j hj : (P sign j hj).count ≤ N := (hP_ex sign j hj).choose_spec.1
  have hP_within sign j hj q : sourceWithin ((P sign j hj).source q) c_s K_s :=
    (hP_ex sign j hj).choose_spec.2 q
  have hQ_ex (sign : Bool) (j : Fin m) (hj : j < p') :=
    hQ_src B'.threshold hAbove_B'_j () (S.evaluation ()) sign σ hσ_loss (piece sign) (J sign)
      (hJK sign) (hJβ sign) j hj
  let Q := fun sign j hj => (hQ_ex sign j hj).choose
  have hQ_within sign j hj : sourceWithin (Q sign j hj).source c_j K_j :=
    (hQ_ex sign j hj).choose_spec
  let c : ℝ := min c_s c_j
  let K : ℝ := max K_s K_j
  have hc_s_le : c ≤ c_s := min_le_left _ _
  have hc_j_le : c ≤ c_j := min_le_right _ _
  have hK_s_le : K_s ≤ K := le_max_left _ _
  have hK_j_le : K_j ≤ K := le_max_right _ _
  have hP_cK sign j hj q : sourceWithin ((P sign j hj).source q) c K :=
    sourceWithin_mono (hP_within sign j hj q) hc_s_le hK_s_le
  have hQ_cK sign j hj : sourceWithin (Q sign j hj).source c K :=
    sourceWithin_mono (hQ_within sign j hj) hc_j_le hK_j_le
  have hSrc_ex (sign : Bool) :=
    glueSourcesAt_of_parts sign σ (piece sign) (hdomain sign) (P sign) (Q sign) (hP_count sign)
      (hP_cK sign) (hQ_cK sign)
  let Src := fun sign => (hSrc_ex sign).choose
  obtain ⟨I⟩ := exists_state_inner_inputs V h' B' σ hdominance piece hsmooth hcentral
    (fun sign hr _ hz => Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces_root_jet
      (S.evaluation ()) ell' input sign hr hz) J Src
    hraw hjoins hnorm hzeroth hfirst (htaylor (Nat.succ_pos _)) hwindow hleading
  let packet : ∀ (i : Unit) (sign : Bool), CoupledPacket (S.evaluation i) sign p' ell' B'.threshold :=
    fun _ sign => coupledPacketOfSeams σ hdominance (piece sign) (hdomain sign) (hsmooth sign) (hcentral sign)
      (J sign) (Src sign)
  let G' : CoupledFamily S.family S.evaluation p' ell' := familyOfPackets B' packet
  have hctrl : CoupledQuantitativeControl G' :=
    CoupledQuantitativeControl.ofInputs I
      (fun hpos => (exists_coupled_inner_proxies G' I hpos).some)
  exact ⟨⟨h', G', hctrl, hlater⟩, rfl⟩

end Hilbert16.Separation
