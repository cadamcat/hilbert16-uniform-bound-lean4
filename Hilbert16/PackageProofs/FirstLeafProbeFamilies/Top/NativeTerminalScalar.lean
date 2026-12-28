import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.FormulaEvaluation
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildScalarValues
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoefficientRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarLower
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalFiniteCoefficients
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalIsolationEstimate
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRequest
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.ScaledTransitionBounds
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
import Hilbert16.Retest.FormalArray
/-!
# Terminal isolation on the actual common family

The fixed compact coefficient room and original transition requests supply
one isolation constant, precision and allowed threshold for both sides,
every member and every requested independent derivative.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- The original finite requests and coefficient room construct the actual
terminal formula evaluations and their common full derivative estimate. -/
theorem probe_native_terminal_scalar
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (Bounds : DifferentiatedPacketBounds S.family S.evaluation)
    (p : Fin m) (ell : Space m) (a : ℝ) (last : p.val + 1 = m)
    (rawPrefix : ∀ sign, (sign, ⟨p.castSucc, prefixCoefficients ell p⟩) ∈ R.labels)
    (uses : ∀ sign, probeChildUse ell sign p a ∈ R.domainUses)
    (transitions : ∀ sign, probeChildTransition ell sign p a ∈ R.transitions)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : R.ordinary.larger ⊆ K)
    (domains : ∀ sign c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
      c ≤ max 0 (childBudget a) + 1 → K ⊆ (C.coefficient sign (Function.update ell p c)).domain)
    (earlier : ∀ c ∈ earlierChildSet C p ell a, ∀ sign t, t ∈ K →
      (C.coefficient sign (Function.update ell p c)).value t = 0) :
    ∃ evaluation : ∀ q sign, FormulaEvaluation (S.evaluation q)
        (childIsolationFormula C sign p ell a) ((S.family.test q).admittedRegion Bounds.threshold sign p .collar),
      (∀ q sign z, z ∈ ((S.family.test q).admittedRegion Bounds.threshold sign p .collar) →
        (evaluation q sign).jet [] z =
          Complex.exp ((a : ℂ) * ((S.family.test q).geometry.determination sign p).scale p z) *
            ((S.evaluation q).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
          ((S.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z) ∧
      ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) ∧
        (∀ q u, H.Ready (S.family.test q).path u → Bounds.threshold.Ready (S.family.test q).path u) ∧
        ∃ constant precision : ℝ, 0 < constant ∧ 0 < precision ∧
          ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
            (S.family.test q).InWindow H z.re → ∀ word ∈ R.derivatives,
              ‖(evaluation q sign).jet word z‖ ≤
                constant * Real.exp (-precision * (S.family.test q).path.joinCost p z.re) := by
  classical
  have hab : a < childBudget a := by
    dsimp [childBudget]
    linarith [le_max_left a 0]
  choose J M gap hJ hdomains hM hbound hgap hgapBudget hgapChild using fun sign =>
    probe_terminal_finite_coefficients C p ell sign a (childBudget a) hab K hK R.derivatives
      (fun c hc hbudget => domains sign c hc hbudget.le)
  obtain ⟨lastFree, hlast⟩ := terminalLevel_free F p last
  let margin := S.controls.epsilon p / 4
  have hmargin : 0 < margin := div_pos (S.controls.epsilon_positive p) (by norm_num)
  have estimates := fun sign => probe_terminal_isolation_estimate Bounds sign a (childBudget a)
    hab last lastFree hlast (transitions sign) K (J sign) (M sign) (gap sign) room
    (hJ sign) (hdomains sign) (hM sign) (hbound sign) (hgap sign) (hgapChild sign)
    (fun c hc t ht => earlier c hc sign t (room ht)) margin hmargin
  choose constant precision hconstant hprecision estimate using estimates
  let commonConstant := max (constant true) (constant false)
  let commonPrecision := min (precision true) (precision false)
  have hcommonConstant : 0 < commonConstant := (hconstant true).trans_le (le_max_left _ _)
  have hcommonPrecision : 0 < commonPrecision := lt_min (hprecision true) (hprecision false)
  have constant_le (sign : Bool) : constant sign ≤ commonConstant := by
    cases sign with
    | false => exact le_max_right _ _
    | true => exact le_max_left _ _
  have precision_le (sign : Bool) : commonPrecision ≤ precision sign := by
    cases sign with
    | false => exact min_le_right _ _
    | true => exact min_le_left _ _
  obtain ⟨Hgeom, hHgeom, scale⟩ := probe_collar_scale_lower S.family
  let H : RateThreshold m := ⟨Bounds.threshold.comparisons ++ Hgeom.comparisons⟩
  have hH : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 :=
    fun e he => (List.mem_append.mp he).elim (Bounds.threshold_expressions e) (hHgeom e)
  let evaluation : ∀ q sign, FormulaEvaluation (S.evaluation q)
      (childIsolationFormula C sign p ell a)
      ((S.family.test q).admittedRegion Bounds.threshold sign p .collar) :=
    fun q sign => childIsolationFormulaEvaluation (S.evaluation q) sign p ell a
      (fun _ hz => hz.1.1)
      (fun z hz => (Bounds.coverage q z hz.2).1 sign _
        (Or.inl ⟨p, prefixCoefficients ell p, rfl, rawPrefix sign,
          BandRoom.fringe_subset_belowSide _ (terminalRoom_collar_subset_fringe _ hz.1)⟩))
      (fun z hz => (Bounds.coverage q z hz.2).1 sign _
        (Or.inr ⟨_, uses sign, rfl, rfl, rfl, Or.inr (Or.inr last), hz.1⟩))
  have hpacket : ∀ q u, H.Ready (S.family.test q).path u →
      Bounds.threshold.Ready (S.family.test q).path u :=
    fun _ _ hr e he => hr e (List.mem_append_left _ he)
  refine ⟨evaluation, ?_, H, hH, hpacket, commonConstant, commonPrecision,
    hcommonConstant, hcommonPrecision, ?_⟩
  · exact fun q sign z hz => childIsolation_empty_geometric_on sign p ell a
      (evaluation q sign) hz hz.1
  · intro q sign z hz hr word hword
    have hRe := scale q sign p z hz (fun e he => hr.2 e (List.mem_append_right _ he))
    rw [S.controls.epsilon_fixed q p] at hRe
    have hscale : margin * (S.family.test q).path.joinCost p z.re ≤
        (((S.family.test q).geometry.determination sign p).scale p z).re := by
      dsimp [margin]
      nlinarith [hRe]
    have hjoin : 0 ≤ (S.family.test q).path.joinCost p z.re :=
      div_nonneg (Real.exp_pos _).le ((S.family.test q).geometry.rates_positive sign p z.re hz.1.1).le
    have h := estimate sign q (evaluation q sign) z hz
      ⟨hr.1, hpacket q z.re hr.2⟩ hscale word hword
    exact h.trans (mul_le_mul (constant_le sign)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (precision_le sign)) hjoin))
      (Real.exp_pos _).le hcommonConstant.le)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
