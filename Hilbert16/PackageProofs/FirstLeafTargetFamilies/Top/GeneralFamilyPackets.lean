import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyCutoffLoss
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamCutoffs
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamDerivativeBounds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.CoupledFamily
import Hilbert16.PackageProofs.TerminalIsolation.CoupledPacket
import Hilbert16.PackageProofs.TerminalIsolation.GluedPieceValues
import Hilbert16.PackageProofs.TerminalIsolation.GluedSourceData
import Hilbert16.PackageProofs.TerminalIsolation.RaisedBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamGlue
import Hilbert16.PackageProofs.TerminalIsolation.SeamJoinSources
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.PackageProofs.TerminalIsolation.UniformPieceSourceData
import Hilbert16.Separation.RateDefects
/-!
# Uniform coupled packets at an arbitrary finite level

All band pieces and all their adjacent join errors are assembled on the
same family. The finite supported sources retain their own bands and stop
at the selected inner joins. One threshold serves all members and seams.
Source: 03-separation.tex:270–294,321–433,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- Actual finite pieces and their common join estimates construct a full
coupled family, including the exact supported defect and owned inner sources. -/
theorem leaf_general_family_packets
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (p : Fin m) (ell : Space m)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S.evaluation q)
      (coupledFormula sign j p ell) (((S.family.test q).geometry.room sign j).domain ∩
        (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (raw : ∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hzero : [] ∈ R.derivatives) (phase : UniformHorizontalPhase S.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (dominance : ∀ q, 2 + ∑ j, |ell j| ≤ (S.family.test q).geometry.sideWeight)
    (K β : ℝ) (hK : 0 < K) (hβ : 0 < β) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1)
    (join : ∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
      H.Ready (S.family.test q).path z.re →
      ‖(piece q sign j hj.le).jet [] z -
        (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
        K * Real.exp (-β * (S.family.test q).path.joinCost j z.re)) :
    ∃ (G : CoupledFamily S.family S.evaluation p ell) (loss : VanishingModulus)
      (rule : ∀ q sign (j : Fin m), j < p → SeamCutoff ((S.family.test q).geometry.room sign j).collar),
      G.bounds.constant = S.bounds.constant ∧ loss.value = (fun u => Real.exp (-u)) ∧
      (∀ q u, G.bounds.threshold.Ready (S.family.test q).path u →
        S.bounds.threshold.Ready (S.family.test q).path u ∧ H.Ready (S.family.test q).path u ∧
        (S.family.test q).workingAnchor ≤ u) ∧
      (∀ q sign, (G.packet q sign).piece = piece q sign ∧
        (G.packet q sign).value = seamGlue (rule q) sign (bandPieceJets (piece q sign)) ∧
        (G.packet q sign).rate = (fun l => seamGlue (rule q) sign
          (fun j => ((S.family.test q).geometry.determination sign j).scale l)) ∧
        (G.packet q sign).joinRule = rule q sign) ∧
      (∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
        signedHeight sign z ≤ ((S.family.test q).geometry.room sign j).good z.re →
        (rule q sign j hj).value z = 0) ∧
      (∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
        ((S.family.test q).geometry.room sign j).good z.re +
          ((S.family.test q).geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z →
        (rule q sign j hj).value z = 1) ∧
      (∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
        ContDiffAt ℝ 1 (rule q sign j hj).value z) ∧
      (∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
        G.bounds.threshold.Ready (S.family.test q).path z.re →
        ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
        logPlusNorm (fderiv ℝ (rule q sign j hj).value z direction) ≤
          loss.value z.re * (S.family.test q).path.joinCost j z.re) ∧
      ∀ q sign r z, ((G.packet q sign).source r).value z ≠ 0 →
        (G.packet q sign).sourceBand r < p →
        signedHeight sign z < ((S.family.test q).geometry.room sign ((G.packet q sign).sourceBand r)).good z.re +
          ((S.family.test q).geometry.room sign ((G.packet q sign).sourceBand r)).collarWidth z.re := by
  classical
  obtain ⟨d, w, seam, hd, hw, hwidth, hliteral, hsmooth, hleft, hright⟩ :=
    leaf_family_seam_cutoffs S.family S.controls
  obtain ⟨Hcut, Dcut, hDcut, hHcut, hlog⟩ :=
    leaf_family_seam_derivative_bounds S.family S.controls phase d hd w hw
      (fun q sign j u hu => ⟨(hwidth q sign j u hu).1, (hwidth q sign j u hu).2.2⟩)
      seam hliteral
  let Hall : RateThreshold m := ⟨H.comparisons ++ Hcut.comparisons⟩
  obtain ⟨B₀, hc₀, hr₀⟩ := leaf_bounds_above_working_anchor S.bounds Hall
    (fun e he => (List.mem_append.mp he).elim (hH e) (hHcut e)) offset anchor clock
  have hlog₀ : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).collar →
      B₀.threshold.Ready (S.family.test q).path z.re → ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ (seam q sign j).value z direction) ≤
        Dcut * (S.family.test q).path.referenceLog j z.re := by
    intro q sign j z hz hr
    exact hlog q sign j z hz (fun e he => (hr₀ q z.re hr).2.1 e (List.mem_append_right _ he))
  obtain ⟨B₁, loss, hc₁, hloss, hr₁, hsmall⟩ :=
    leaf_family_cutoff_loss S.family S.evaluation B₀ (fun q sign j => (seam q sign j).value)
      Dcut hDcut.le hlog₀
  obtain ⟨HP, hHP, _, KP, hKP, hpieces⟩ := exists_uniform_piece_source_data B₁ p ell raw hzero
  obtain ⟨HQ, hHQ, hseams⟩ := exists_uniform_seam_join_sources (C := C) S.family loss hK hβ
  let Hboth : RateThreshold m := ⟨HP.comparisons ++ HQ.comparisons⟩
  have hboth : familyGate S.family Hboth := fun e he => (List.mem_append.mp he).elim (hHP e) (hHQ e)
  let B := raisedBounds B₁ hboth
  have hrB : ∀ q u, B.threshold.Ready (S.family.test q).path u → B₁.threshold.Ready (S.family.test q).path u :=
    fun _ _ hr e he => hr e (List.mem_append_left _ he)
  have hrP : ThresholdAbove S.family B.threshold HP :=
    fun _ _ hr e he => hr e (List.mem_append_right _ (List.mem_append_left _ he))
  have hrQ : ThresholdAbove S.family B.threshold HQ :=
    fun _ _ hr e he => hr e (List.mem_append_right _ (List.mem_append_right _ he))
  have ready q u (hr : B.threshold.Ready (S.family.test q).path u) := hr₀ q u (hr₁ q u (hrB q u hr))
  let c := min (B₁.sourcePrecision / 2) (min (β / 2) 1)
  let bound := max KP (2 * K)
  have hc : 0 < c := lt_min (half_pos B₁.sourcePrecision_positive) (lt_min (half_pos hβ) zero_lt_one)
  have hb : 0 < bound := lt_of_lt_of_le hKP (le_max_left _ _)
  let rule := fun q sign j (_ : j < p) => seam q sign j
  have packet (q : ℕ) (sign : Bool) : ∃ packet : CoupledPacket (S.evaluation q) sign p ell B.threshold,
      packet.piece = piece q sign ∧
      packet.value = seamGlue (rule q) sign (bandPieceJets (piece q sign)) ∧
      packet.rate = (fun l => seamGlue (rule q) sign
        (fun j => ((S.family.test q).geometry.determination sign j).scale l)) ∧
      packet.joinRule = rule q sign ∧ packet.joinConstant = K ∧ packet.joinPrecision = β ∧
      packet.sourceCount ≤ m * (B₁.sourceCount + m * m * B₁.sourceCount) + m ∧
      (∀ r, c ≤ (packet.source r).precision ∧ (packet.source r).prefactor ≤ bound ∧ c ≤ (packet.source r).costLower) ∧
      ∀ r z, (packet.source r).value z ≠ 0 → packet.sourceBand r < p →
        signedHeight sign z < ((S.family.test q).geometry.room sign (packet.sourceBand r)).good z.re +
          ((S.family.test q).geometry.room sign (packet.sourceBand r)).collarWidth z.re := by
    have hP j (hj : j ≤ p) := hpieces B.threshold hrP q sign j hj (piece q sign j hj)
    let count := fun j hj => (hP j hj).choose
    let source := fun j hj => (hP j hj).choose_spec.choose
    have hPspec j hj := (hP j hj).choose_spec.choose_spec
    have hPwithin j hj r : c ≤ (source j hj r).precision ∧
        (source j hj r).prefactor ≤ bound ∧ c ≤ (source j hj r).costLower := by
      have h := (hPspec j hj).2.2.2 r
      exact ⟨(min_le_left _ _).trans h.1, h.2.1.trans (le_max_left _ _), (min_le_left _ _).trans h.2.2⟩
    have hQ (j : Fin m) (hj : j < p) :
        ∃ Q : PacketSource (S.evaluation q) sign
          ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ B.threshold,
          Q.mechanism = .join j (Nat.lt_succ_self _) ∧
          (∀ z ∈ ((S.family.test q).geometry.room sign j).collar,
            Q.value z = ((piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
              (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z -
              (piece q sign j hj.le).jet [] z) *
              (fderiv ℝ (rule q sign j hj).value z Complex.I - Complex.I * fderiv ℝ (rule q sign j hj).value z 1)) ∧
          Q.costLower = 1 ∧ Q.precision = β / 2 ∧ Q.prefactor = 2 * K := by
      obtain ⟨Q, hm, hv, _, _, hlow, hprec, hpref⟩ :=
        hseams B.threshold hrQ q (S.evaluation q) sign j (by omega) (rule q sign j hj).value
          ((piece q sign j hj.le).jet [])
          ((piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [])
          (fun z hz hr dir hd => hsmall q sign j z hz (hrB q z.re hr) dir hd)
          (fun z hz hr => join q sign j hj z hz
            (fun e he => (ready q z.re hr).2.1 e (List.mem_append_left _ he)))
      exact ⟨Q, hm, hv, hlow, hprec, hpref⟩
    let joins := fun j hj => (hQ j hj).choose
    have hQspec j hj := (hQ j hj).choose_spec
    have hQwithin j hj : c ≤ (joins j hj).precision ∧
        (joins j hj).prefactor ≤ bound ∧ c ≤ (joins j hj).costLower := by
      rw [(hQspec j hj).2.2.2.1, (hQspec j hj).2.2.2.2, (hQspec j hj).2.2.1]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _), le_max_right _ _,
        (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨total, band, sources, hcount, hband, hsupp, hstop, hexact, hwithin⟩ :=
      exists_glued_source_data sign (rule q) (fun s j hj => hleft q s j) (fun s j hj => hright q s j)
        (piece q sign) (fun j hj z hz _ => (B.coverage q z hz.2).1 sign _
          (Or.inl ⟨j, prefixCoefficients ell j, rfl, raw sign j hj, hz.1⟩))
        count source (fun j hj => (hPspec j hj).2.1)
        (fun j hj => (hPspec j hj).2.2.1) joins (fun j hj => (hQspec j hj).1)
        (fun j hj => (hQspec j hj).2.1) (fun j hj => (hPspec j hj).1) hPwithin hQwithin
    let actual := packetOfSourceData (rule q) (fun s j hj => hleft q s j) (fun s j hj => hright q s j)
      (dominance q) (piece q sign)
      (fun j hj z hz _ => (B.coverage q z hz.2).1 sign _
          (Or.inl ⟨j, prefixCoefficients ell j, rfl, raw sign j hj, hz.1⟩))
      K β hK hβ
      (fun j hj z hz hr => join q sign j hj z hz
        (fun e he => (ready q z.re hr.2).2.1 e (List.mem_append_left _ he)))
      total band hband sources hsupp hstop hexact
    exact ⟨actual, rfl, rfl, rfl, rfl, rfl, rfl, hcount, hwithin, hstop⟩
  let packets := fun q sign => (packet q sign).choose
  have spec q sign := (packet q sign).choose_spec
  let G := familyOfUniformPackets B packets (m * (B₁.sourceCount + m * m * B₁.sourceCount) + m) c bound hc hb
    (fun q sign => (spec q sign).2.2.2.2.2.2.1)
    (fun q sign => (spec q sign).2.2.2.2.2.2.2.1)
    (fun q sign => by
      change c ≤ (packets q sign).joinPrecision
      rw [(spec q sign).2.2.2.2.2.1]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    (fun q sign => by
      change (packets q sign).joinConstant ≤ bound
      rw [(spec q sign).2.2.2.2.1]
      exact (show K ≤ 2 * K by linarith).trans (le_max_right _ _))
  refine ⟨G, loss, rule, hc₁.trans hc₀, hloss, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q u hr
    exact ⟨(ready q u hr).1, fun e he => (ready q u hr).2.1 e (List.mem_append_left _ he), (ready q u hr).2.2⟩
  · intro q sign
    exact ⟨(spec q sign).1, (spec q sign).2.1, (spec q sign).2.2.1, (spec q sign).2.2.2.1⟩
  · exact fun q sign j _ => hleft q sign j
  · exact fun q sign j _ => hright q sign j
  · exact fun q sign j _ z hz => (hsmooth q sign j z hz).of_le (by simp)
  · exact fun q sign j _ z hz hr => hsmall q sign j z hz (hrB q z.re hr)
  · exact fun q sign => (spec q sign).2.2.2.2.2.2.2.2

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
