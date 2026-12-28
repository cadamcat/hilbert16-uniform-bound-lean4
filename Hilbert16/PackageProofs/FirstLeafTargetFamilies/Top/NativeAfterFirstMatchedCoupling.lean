import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeAfterFirstSelectedCoupling
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeSelectedChildWithIsolations
import Hilbert16.Retest.PrefixSupport
/-!
# Matching next isolation after the selected first coordinate

The complete finite earlier-child construction supplies one selected
first-coordinate coupling. Its certified successors keep all existing
data and retain old-join identities and decay, and the full scalar isolation
constructs the next coupling on that same family. Finite increasing
induction also constructs all earlier children of the selected next coordinate.
Source: 03-separation.tex:270–294,1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The original root constructs the selected first coordinate and all
old-join identities on its actual later successor families. -/
theorem leaf_native_after_first_matched_coupling
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S) (hp : C.firstBand.val + 1 < m)
    {G : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ i, (P.selected i).history = S.history i)
    (control₀ : ∀ i, (P.selected i).control.far.threshold = Q.far.threshold)
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand)
    (hwindow : 2 ≤ R.collarWindowConstant)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∃ (ε₁ : ℝ) (hε₁ : 0 < ε₁) (R₁ : PacketRequest m n k b) (shift₁ : ℝ)
      (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
      (G₁ : CoupledFamily S₁.family S₁.evaluation ⟨C.firstBand.val + 1, hp⟩
        (exponentCoordinates m ν))
      (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁),
      0 ≤ shift₁ ∧ (leafChildRequest C (exponentCoordinates m ν) R C.firstBand (exponentCoordinates m ν C.firstBand) ε₁ hε₁).Refines R₁ ∧
      LaterRequestExtension R R₁ ∧ R₁.retainedJoins = insert C.firstBand R.retainedJoins ∧
      S₁.Exact ∧ S₁.StartFloor ∧ S.Successor shift₁ S₁ ∧ ExpressionsKept S.family S₁.family ∧
      (∃ t ∈ S₁.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₁.family ∧ D.uniform_forward_anchors.certified R₁ S₁ ∧
      S₁.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R C.firstBand (exponentCoordinates m ν C.firstBand) ε₁ hε₁)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₁.family.test q).workingAnchor ≤ (S₁.family.test q).path.anchor + (offset + shift₁)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₁ ∧
      G₁.bounds.constant = S₁.bounds.constant ∧ Q₁.far.threshold = G₁.bounds.threshold ∧
      (∀ q, (P₁.selected q).history = S₁.history q ∧
        (P₁.selected q).control.far.threshold = Q₁.far.threshold ∧
        (P₁.selected q).coupled.bounds.threshold = G₁.bounds.threshold) ∧
      Q₁.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      (let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
      ∀ (hp₂ : p₁.val + 1 < m) (a₂ : ℝ),
        a₂ = exponentCoordinates m ν p₁ ∨
          a₂ ∈ earlierChildSet C p₁ (exponentCoordinates m ν) (exponentCoordinates m ν p₁) →
        ∀ (ε₂ : ℝ) (hε₂ : 0 < ε₂),
    ∃ (R₂ : PacketRequest m n k b) (minShift : ℝ),
      0 ≤ minShift ∧ R₂.backstep ≤ R₁.backstep + minShift ∧
      (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ ε₂ hε₂).Refines R₂ ∧
      LaterRequestExtension R₁ R₂ ∧ OrdinaryRoomFits C R₁ R₂ ∧
      R₂.retainedJoins = insert p₁ R₁.retainedJoins ∧ 2 ≤ R₂.collarWindowConstant ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧
      ∀ shift₂ : ℝ, minShift ≤ shift₂ →
      ∃ S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂,
        S₂.Exact ∧ S₂.StartFloor ∧ S₁.Successor shift₂ S₂ ∧
        ExpressionsKept S₁.family S₂.family ∧
        (∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
        S₂.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ ε₂ hε₂)
          D.uniform_forward_anchors.growthBound ∧
        (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + ((offset + shift₁) + shift₂)) ∧
        PacketLabelGrowth S₂.family S₂.evaluation (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ ε₂ hε₂)
          (D.uniform_forward_anchors.growthBound (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ 1 zero_lt_one)) ∧
        (∀ q, PacketLabelGrowth (D.availability.state (S₂.history q)).family
          (D.availability.state (S₂.history q)).evaluation (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ ε₂ hε₂)
          (D.uniform_forward_anchors.growthBound (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ 1 zero_lt_one))) ∧
    ∃ (piece : ∀ q sign (j : Fin m), j ≤ p₁ → FormulaEvaluation (S₂.evaluation q)
      (coupledFormula sign j ⟨p₁.val + 1, hp₂⟩ (Function.update (exponentCoordinates m ν) p₁ a₂))
        (((S₂.family.test q).geometry.room sign j).domain ∩
          (S₂.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p₁ a₂) j⟩)),
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      (∀ q sign (j j' : Fin m) (hj : j < p₁) (hj' : j' ≤ p₁), j'.val = j.val + 1 →
        ∀ z, z ∈ ((S₂.family.test q).geometry.room sign j).collar →
          H.Ready (S₂.family.test q).path z.re →
          z ∈ ((S₁.family.test q).geometry.room sign j).collar ∧
          (piece q sign j hj.le).jet [] z - (piece q sign j' hj').jet [] z =
            (((G₁.packet q sign).piece j hj.le).jet [] z -
              ((G₁.packet q sign).piece j' hj').jet [] z) *
              Complex.exp ((a₂ : ℂ) * ((S₂.family.test q).geometry.determination sign j).scale p₁ z) +
            ((G₁.packet q sign).piece j' hj').jet [] z *
              (Complex.exp ((a₂ : ℂ) * ((S₂.family.test q).geometry.determination sign j).scale p₁ z) -
                Complex.exp ((a₂ : ℂ) * ((S₂.family.test q).geometry.determination sign j').scale p₁ z))) ∧
    ∃ (K c : ℝ) (Hdecay : RateThreshold m), 0 < K ∧ 0 < c ∧
      (∀ e ∈ Hdecay.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j : Fin m) (hj : j < p₁) z,
        z ∈ ((S₂.family.test q).geometry.room sign j).collar →
        Hdecay.Ready (S₂.family.test q).path z.re →
        ‖(piece q sign j hj.le).jet [] z -
          (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p₁.isLt⟩
            (by change j.val + 1 ≤ p₁.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          K * Real.exp (-c * (S₂.family.test q).path.joinCost j z.re)) ∧
      (let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
      ∀ hp₂ : p₁.val + 1 < m,
      let a₂ := leafFirstChild C ν p₁
    ∃ (ε₂ : ℝ) (hε₂ : 0 < ε₂) (R₂ : PacketRequest m n k b) (shift₂ : ℝ)
      (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
      (G₂ : CoupledFamily S₂.family S₂.evaluation ⟨p₁.val + 1, hp₂⟩
        (Function.update (exponentCoordinates m ν) p₁ a₂))
      (Q₂ : CoupledQuantitativeControl G₂) (P₂ : SelectedCoupledFamily D.pathSupply G₂),
      0 ≤ shift₂ ∧ (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ ε₂ hε₂).Refines R₂ ∧
      LaterRequestExtension R₁ R₂ ∧ R₂.retainedJoins = insert p₁ R₁.retainedJoins ∧
      S₂.Exact ∧ S₂.StartFloor ∧ S₁.Successor shift₂ S₂ ∧ ExpressionsKept S₁.family S₂.family ∧
      (∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
      S₂.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ ε₂ hε₂)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + ((offset + shift₁) + shift₂)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧
      G₂.bounds.constant = S₂.bounds.constant ∧ Q₂.far.threshold = G₂.bounds.threshold ∧
      (∀ q, (P₂.selected q).history = S₂.history q ∧
        (P₂.selected q).control.far.threshold = Q₂.far.threshold ∧
        (P₂.selected q).coupled.bounds.threshold = G₂.bounds.threshold) ∧
      Q₂.cutoffLoss.value = (fun u => Real.exp (-u))) ∧
      (let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
      ∀ hp₂ : p₁.val + 1 < m,
    ∃ (ε₂ : ℝ) (hε₂ : 0 < ε₂) (R₂ : PacketRequest m n k b) (shift₂ : ℝ)
      (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
      (G₂ : CoupledFamily S₂.family S₂.evaluation ⟨p₁.val + 1, hp₂⟩
        (exponentCoordinates m ν))
      (Q₂ : CoupledQuantitativeControl G₂) (P₂ : SelectedCoupledFamily D.pathSupply G₂),
      0 ≤ shift₂ ∧ (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ (exponentCoordinates m ν p₁) ε₂ hε₂).Refines R₂ ∧
      LaterRequestExtension R₁ R₂ ∧ R₂.retainedJoins = insert p₁ R₁.retainedJoins ∧
      S₂.Exact ∧ S₂.StartFloor ∧ S₁.Successor shift₂ S₂ ∧ ExpressionsKept S₁.family S₂.family ∧
      (∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
      S₂.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ (exponentCoordinates m ν p₁) ε₂ hε₂)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + ((offset + shift₁) + shift₂)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧
      G₂.bounds.constant = S₂.bounds.constant ∧ Q₂.far.threshold = G₂.bounds.threshold ∧
      (∀ q, (P₂.selected q).history = S₂.history q ∧
        (P₂.selected q).control.far.threshold = Q₂.far.threshold ∧
        (P₂.selected q).coupled.bounds.threshold = G₂.bounds.threshold) ∧
      Q₂.cutoffLoss.value = (fun u => Real.exp (-u))) ∧
      let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
      ∀ hp₂ : p₁.val + 1 < m,
    ∃ (ε₂ : ℝ) (hε₂ : 0 < ε₂) (R₂ : PacketRequest m n k b) (shift₂ : ℝ)
      (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
      (G₂ : CoupledFamily S₂.family S₂.evaluation ⟨p₁.val + 1, hp₂⟩
        (exponentCoordinates m ν))
      (Q₂ : CoupledQuantitativeControl G₂) (P₂ : SelectedCoupledFamily D.pathSupply G₂),
      0 ≤ shift₂ ∧ (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ (exponentCoordinates m ν p₁) ε₂ hε₂).Refines R₂ ∧
      LaterRequestExtension R₁ R₂ ∧ R₂.retainedJoins = insert p₁ R₁.retainedJoins ∧
      S₂.Exact ∧ S₂.StartFloor ∧ S₁.Successor shift₂ S₂ ∧ ExpressionsKept S₁.family S₂.family ∧
      (∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
      S₂.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ (exponentCoordinates m ν p₁) ε₂ hε₂)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + ((offset + shift₁) + shift₂)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧
      G₂.bounds.constant = S₂.bounds.constant ∧ Q₂.far.threshold = G₂.bounds.threshold ∧
      (∀ q, (P₂.selected q).history = S₂.history q ∧
        (P₂.selected q).control.far.threshold = Q₂.far.threshold ∧
        (P₂.selected q).coupled.bounds.threshold = G₂.bounds.threshold) ∧
      Q₂.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∃ (earlier : ∀ q, EarlierChildrenUpgraded (P₁.selected q) (exponentCoordinates m ν p₁))
        (I : ∀ q, ChildIsolation (P₁.selected q) (exponentCoordinates m ν p₁) (earlier q) hp₂)
        (Kiso ciso : ℝ), 0 < Kiso ∧ 0 < ciso ∧
        ∀ q, HEq (I q).next (P₂.selected q) ∧ (I q).constant = Kiso ∧ (I q).precision = ciso := by
  obtain ⟨ε₁, hε₁, R₁, shift₁, S₁, G₁, Q₁, P₁, hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, hconstant, hfar, hP, hloss, oldNext, leastNext, selectedNext⟩ :=
    leaf_native_after_first_selected_coupling ν first S certified hp Q P
      exact₀ history₀ control₀ joins hwindow items clock offset anchor
  refine ⟨ε₁, hε₁, R₁, shift₁, S₁, G₁, Q₁, P₁, hshift, href, hext, hjoins,
    hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
    hitems, hconstant, hfar, hP, hloss, oldNext, leastNext, selectedNext, ?_⟩
  dsimp only
  intro hp₂
  let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
  have nextJoins : ∀ j ∈ R₁.retainedJoins, j < p₁ := by
    intro j hj
    rw [hjoins] at hj
    have hnext : C.firstBand < p₁ := by change C.firstBand.val < C.firstBand.val + 1; omega
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hnext
    · exact (joins j hj).trans hnext
  exact leaf_native_selected_child_with_isolations ν first p₁ hp₂ (Nat.succ_pos _)
    S₁ hcert Q₁ P₁ hexact (fun q => (hP q).1) (fun q => (hP q).2.1)
    nextJoins hitems hclock (offset + shift₁) hoffset

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
