import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FamilyCutoffLoss
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FamilyJoinSources
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlue
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstPieceSources
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSeamPins
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSourceCollection
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceRegularity
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamCutoffs
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamDerivativeBounds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SeamValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.WeightedSource
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.WorkingBounds
/-!
# Finite supported sources from a full first join estimate

The actual finite pieces and their join estimate are used on the same
selected family, with one strengthened threshold throughout.
Source: 03-separation.tex:174–205,270–294,1065–1116,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- An arbitrary full first join estimate gives exact finite sources for
its actual interpolation; no least-child property is used. -/
theorem probe_first_sources_from_join
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (hp : C.firstBand.val + 1 < m) (ell : Space m)
    (piece : ∀ q sign (j : Fin m), j ≤ (⟨C.firstBand.val + 1, hp⟩ : Fin m) →
      FormulaEvaluation (S.evaluation q) (coupledFormula sign j ⟨C.firstBand.val + 1, hp⟩ ell)
        (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (raw : ∀ sign j, j ≤ (⟨C.firstBand.val + 1, hp⟩ : Fin m) →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hzero : [] ∈ R.derivatives) (phase : UniformHorizontalPhase S.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1)
    (join : ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign C.firstBand).collar →
      H.Ready (S.family.test q).path z.re →
      ‖(piece q sign C.firstBand (by change C.firstBand.val ≤ C.firstBand.val + 1; omega)).jet [] z -
        (piece q sign ⟨C.firstBand.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
        K * Real.exp (-c * (S.family.test q).path.joinCost C.firstBand z.re)) :
    ∃ (B : DifferentiatedPacketBounds S.family S.evaluation) (loss : VanishingModulus)
      (w : ℕ → Fin m → ℝ → ℝ)
      (rule : ∀ q sign j, SeamCutoff ((S.family.test q).geometry.room sign j).collar)
      (count : ℕ → Bool → ℕ)
      (source : ∀ q sign, Fin (count q sign) → PacketSource (S.evaluation q) sign ⟨C.firstBand.val + 1, hp⟩ B.threshold),
      B.constant = S.bounds.constant ∧ loss.value = (fun u => Real.exp (-u)) ∧
      (∀ q u, B.threshold.Ready (S.family.test q).path u →
        S.bounds.threshold.Ready (S.family.test q).path u ∧ H.Ready (S.family.test q).path u ∧
        (S.family.test q).workingAnchor ≤ u) ∧
      (∀ q j, ContDiff ℝ (⊤ : ℕ∞) (w q j)) ∧
      (∀ q sign j u, ((S.family.test q).geometry.room sign j).start < u →
        0 < w q j u ∧ w q j u ≤ ((S.family.test q).geometry.room sign j).collarWidth u) ∧
      (∀ q sign j, (rule q sign j).value =
        probeFirstCutoff ((S.family.test q).geometry.room sign j) (w q j)) ∧
      (∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).collar →
        ContDiffAt ℝ (⊤ : ℕ∞) (rule q sign j).value z) ∧
      (∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).collar →
        signedHeight sign z ≤ ((S.family.test q).geometry.room sign j).good z.re →
        (rule q sign j).value z = 0) ∧
      (∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).collar →
        ((S.family.test q).geometry.room sign j).good z.re +
          ((S.family.test q).geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z →
        (rule q sign j).value z = 1) ∧
      (∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).collar →
        B.threshold.Ready (S.family.test q).path z.re →
        ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
        logPlusNorm (fderiv ℝ (rule q sign j).value z direction) ≤
          loss.value z.re * (S.family.test q).path.joinCost j z.re) ∧
      (∀ q sign, count q sign ≤ B.sourceCount + 1) ∧
      (∀ q sign r, Function.support (source q sign r).value ⊆
        ((S.family.test q).geometry.room sign ⟨C.firstBand.val + 1, hp⟩).domain) ∧
      (∀ q sign z, z ∈ coupledDomain (S.family.test q).geometry sign ⟨C.firstBand.val + 1, hp⟩ →
        B.threshold.Ready (S.family.test q).path z.re →
        fderiv ℝ (probeFirstGlue ((S.family.test q).geometry.room sign C.firstBand)
          (w q C.firstBand) ((piece q sign C.firstBand (by change C.firstBand.val ≤ C.firstBand.val + 1; omega)).jet [])
          ((piece q sign ⟨C.firstBand.val + 1, hp⟩ le_rfl).jet [])) z Complex.I -
        Complex.I * fderiv ℝ (probeFirstGlue ((S.family.test q).geometry.room sign C.firstBand)
          (w q C.firstBand) ((piece q sign C.firstBand (by change C.firstBand.val ≤ C.firstBand.val + 1; omega)).jet [])
          ((piece q sign ⟨C.firstBand.val + 1, hp⟩ le_rfl).jet [])) z 1 = ∑ r, (source q sign r).value z) ∧
      ∀ q sign r,
        min B.sourcePrecision (min (c / 2) 1) ≤ (source q sign r).precision ∧
        (source q sign r).prefactor ≤ max B.constant (2 * K) ∧
        min B.sourcePrecision (min (c / 2) 1) ≤ (source q sign r).costLower := by
  classical
  let p : Fin m := ⟨C.firstBand.val + 1, hp⟩
  have hp1 : p.val = 1 := by dsimp [p]; rw [C.firstBand_zero]
  have hroot : C.firstBand ≤ p := (by change C.firstBand.val ≤ C.firstBand.val + 1; omega)
  obtain ⟨d, w, rule, hd, hw, hwidth, hliteral, hsmooth, hleft, hright⟩ :=
    probe_family_seam_cutoffs S.family S.controls
  obtain ⟨Hcut, Dcut, hDcut, hHcut, hlog⟩ :=
    probe_family_seam_derivative_bounds S.family S.controls phase d hd w hw
      (fun q sign j u hu => ⟨(hwidth q sign j u hu).1, (hwidth q sign j u hu).2.2⟩)
      rule hliteral
  let Hall : RateThreshold m := ⟨H.comparisons ++ Hcut.comparisons⟩
  obtain ⟨B₀, hconstant₀, hready₀⟩ := probe_bounds_above_working_anchor S.bounds Hall
    (fun e he => (List.mem_append.mp he).elim (hH e) (hHcut e)) M offset clock
  have hlog₀ : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).collar →
      B₀.threshold.Ready (S.family.test q).path z.re →
      ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ (rule q sign j).value z direction) ≤
        Dcut * (S.family.test q).path.referenceLog j z.re := by
    intro q sign j z hz hr
    exact hlog q sign j z hz (fun e he => (hready₀ q z.re hr).2.1 e (List.mem_append_right _ he))
  obtain ⟨B₁, loss, hconstant₁, hloss, hready₁, hsmall⟩ :=
    probe_family_cutoff_loss S.family S.evaluation B₀ (fun q sign j => (rule q sign j).value)
      Dcut hDcut.le hlog₀
  obtain ⟨B, J, hconstant₂, hready₂, hJ⟩ :=
    probe_family_join_sources S.family S.evaluation B₁ C.firstBand hp
      (fun q sign => (rule q sign C.firstBand).value)
      (fun q sign => (piece q sign C.firstBand hroot).jet [])
      (fun q sign => (piece q sign p le_rfl).jet []) K c Dcut hK hc hDcut.le
      (fun q sign z hz hr => hlog₀ q sign C.firstBand z hz (hready₁ q z.re hr))
      (fun q sign z hz hr => join q sign z hz
        (fun e he => (hready₀ q z.re (hready₁ q z.re hr)).2.1 e (List.mem_append_left _ he)))
  have hready : ∀ q u, B.threshold.Ready (S.family.test q).path u →
      S.bounds.threshold.Ready (S.family.test q).path u ∧ H.Ready (S.family.test q).path u ∧
      (S.family.test q).workingAnchor ≤ u := by
    intro q u hr
    have h := hready₀ q u (hready₁ q u (hready₂ q u hr))
    exact ⟨h.1, fun e he => h.2.1 e (List.mem_append_left _ he), h.2.2⟩
  have hregular := fun q sign j hj => probe_coupled_piece_contDiffOn (S.evaluation q)
    sign j p ell (piece q sign j hj)
  have collection : ∀ q sign, ∃ (N : ℕ)
      (sources : Fin N → PacketSource (S.evaluation q) sign p B.threshold),
      N ≤ B.sourceCount + 1 ∧
      (∀ r, Function.support (sources r).value ⊆ ((S.family.test q).geometry.room sign p).domain) ∧
      (∀ z ∈ coupledDomain (S.family.test q).geometry sign p,
        B.threshold.Ready (S.family.test q).path z.re →
        fderiv ℝ (probeFirstGlue ((S.family.test q).geometry.room sign C.firstBand)
          (w q C.firstBand) ((piece q sign C.firstBand hroot).jet []) ((piece q sign p le_rfl).jet [])) z Complex.I -
        Complex.I * fderiv ℝ (probeFirstGlue ((S.family.test q).geometry.room sign C.firstBand)
          (w q C.firstBand) ((piece q sign C.firstBand hroot).jet []) ((piece q sign p le_rfl).jet [])) z 1 =
          ∑ r, (sources r).value z) ∧
      ∀ r, min B.sourcePrecision (min (c / 2) 1) ≤ (sources r).precision ∧
        (sources r).prefactor ≤ max B.constant (2 * K) ∧
        min B.sourcePrecision (min (c / 2) 1) ≤ (sources r).costLower := by
    intro q sign
    obtain ⟨N, outer, hN, _, hsupport, hexact, hbounds⟩ :=
      probe_first_step_piece_sources B p hp1 ell raw hzero q sign p le_rfl (piece q sign p le_rfl)
    let cutoff := probeFirstCutoff ((S.family.test q).geometry.room sign C.firstBand) (w q C.firstBand)
    have hcutoff : (rule q sign C.firstBand).value = cutoff := hliteral q sign C.firstBand
    have hj := hJ q sign
    have hsource := probe_first_source_collection (H := B.threshold) (S.evaluation q) sign p hp1 hroot ell
      (piece q sign)
      (fun j hj z hz => (B.coverage q z hz.2).1 sign _ (Or.inl ⟨j, _, rfl, raw sign j hj, hz.1⟩))
      (hregular q sign) (w q C.firstBand) (hw q C.firstBand)
      (fun u hu => ⟨(hwidth q sign C.firstBand u hu).1, (hwidth q sign C.firstBand u hu).2.1⟩)
      outer hsupport hexact (J q sign)
      (by simpa only [hcutoff] using hj.2.1) hj.2.2.1
    refine ⟨N + 1, probeFirstSources outer cutoff (probeFirstCutoff_norm_le _ _) (J q sign),
      Nat.add_le_add_right hN 1, hsource.1,
      fun z hz hr => hsource.2 z hz
        ⟨(sub_le_self _ R.backstep_nonnegative).trans (hready q z.re hr).2.2, hr⟩, ?_⟩
    intro r
    simpa only [hj.2.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2] using
      probeFirstSources_bounds outer cutoff (probeFirstCutoff_norm_le _ _) (J q sign)
        B.sourcePrecision B.constant hbounds r
  choose count source hcount hsupport hexact hbounds using collection
  exact ⟨B, loss, w, rule, count, source, hconstant₂.trans (hconstant₁.trans hconstant₀),
    hloss, hready, hw,
    (fun q sign j u hu => ⟨(hwidth q sign j u hu).1, (hwidth q sign j u hu).2.1⟩),
    hliteral, hsmooth, hleft, hright,
    (fun q sign j z hz hr => hsmall q sign j z hz (hready₂ q z.re hr)),
    hcount, hsupport, hexact, hbounds⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
