import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.CentralJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.Assemble
import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.FinalJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SourceDefects
/-! # Defects of bin-weighted extractions -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

/-- Analyticity of a lifted function is inherited along an equality of lifted functions. -/
private theorem liftedFunction_analytic_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (hgh : g = h)
    (hh : ∀ r, AnalyticOnNhd ℂ (h.value r) (h.domain r)) :
    ∀ r, AnalyticOnNhd ℂ (g.value r) (g.domain r) := by
  intro r
  cases hgh
  exact hh r

/-- The representatives of `holomorphicLiftedFunction` are holomorphic. -/
private theorem holomorphicLifted_analytic {Tag : Type} {d : ℕ} {U : Set (ComplexSpace d)}
    {F : ComplexSpace d → ℂ} (hopen : IsOpen U) (hF : AnalyticOnNhd ℂ F U) :
    ∀ r, AnalyticOnNhd ℂ
      ((ExactZeroCharts.holomorphicLiftedFunction Tag d U F hopen hF).value r)
      ((ExactZeroCharts.holomorphicLiftedFunction Tag d U F hopen hF).domain r) :=
  fun _ => hF

/-- The prefix raw function of a label that is central, on a band without bins, or of a
negative charge has holomorphic representatives. -/
private theorem prefixRaw_analytic_of_branches (sign : Bool) (l : PacketLabel m)
    (h : (l.1 : ℕ) ≤ ↑X.lead ∨ X.binLimit ≤ (l.1 : ℕ) ∨ ¬ (0 ≤ X.charge l.2)) :
    ∀ r, AnalyticOnNhd ℂ ((X.prefixRaw sign l).value r) ((X.prefixRaw sign l).domain r) := by
  intro r
  by_cases hlead : (l.1 : ℕ) ≤ ↑X.lead
  · have hraw : X.prefixRaw sign l = X.centralLifted := by
      unfold MixedWeightedChart.prefixRaw
      rw [if_pos hlead]
    exact liftedFunction_analytic_transport hraw
      (fun _ => by
        simpa [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction]
          using X.central_analytic) r
  · by_cases hν : 0 ≤ X.charge l.2
    · have hb : ¬ (l.1 : ℕ) < X.binLimit := by
        rcases h with h1 | h2 | h3
        · exact absurd h1 hlead
        · omega
        · exact absurd hν h3
      have hraw : X.prefixRaw sign l =
          ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
            ((X.rawPres _ hν true (X.finalBin l.2)).extractDomain l.1.val)
            ((X.rawPres _ hν true (X.finalBin l.2)).extract l.1.val
              (Nat.lt_succ_iff.mp l.1.isLt) l.2)
            ((X.rawPres _ hν true (X.finalBin l.2)).isOpen_extractDomain l.1.val)
            ((X.rawPres _ hν true (X.finalBin l.2)).analyticOnNhd_extract l.1.val
              (Nat.lt_succ_iff.mp l.1.isLt) l.2) := by
        unfold MixedWeightedChart.prefixRaw
        rw [if_neg hlead, dif_pos hν, if_neg hb]
      exact liftedFunction_analytic_transport hraw
        (fun _ => by
          simpa only [ExactZeroCharts.holomorphicLiftedFunction] using
            (X.rawPres _ hν true (X.finalBin l.2)).analyticOnNhd_extract l.1.val
              (Nat.lt_succ_iff.mp l.1.isLt) l.2) r
    · have hraw : X.prefixRaw sign l = zeroLifted (FlagLift F) (n + k) := by
        unfold MixedWeightedChart.prefixRaw
        rw [if_neg hlead, dif_neg hν]
      exact liftedFunction_analytic_transport hraw
        (fun _ => by
          simpa [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction] using
            (analyticOnNhd_const : AnalyticOnNhd ℂ
              (fun _ : ComplexSpace (n + k) => (0 : ℂ)) Set.univ)) r

/-- The raw function of a requested label whose band is not a weighted band of nonnegative
charge has holomorphic representatives: it is central, absent, terminal, on a band without
bins, or of a negative charge. -/
private theorem raw_analytic_of_not_weighted (sign : Bool) (j : Fin m) (α : Space j.val)
    (h : ¬ X.LabelWeighted array sign j α ∨ ¬ (0 ≤ X.charge α)) :
    ∀ r, AnalyticOnNhd ℂ
      ((((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩).value r)
      ((((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩).domain r) := by
  have hmain : ∀ r, AnalyticOnNhd ℂ
      ((mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw
        sign ⟨j.castSucc, α⟩).value r)
      ((mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw
        sign ⟨j.castSucc, α⟩).domain r) := by
    intro r
    by_cases hroot : (j.castSucc : Fin (m + 1)) = 0
    · have hraw : mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
          X.prefixRaw sign ⟨j.castSucc, α⟩ = X.centralLifted := by
        unfold mixedRaw
        rw [if_pos hroot]
      exact liftedFunction_analytic_transport hraw
        (fun _ => by
          simpa [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction]
            using X.central_analytic) r
    · by_cases habsent : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign
          ⟨j.castSucc, α⟩
      · have hraw : mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
            X.prefixRaw sign ⟨j.castSucc, α⟩ = zeroLifted (FlagLift F) (n + k) := by
          unfold mixedRaw
          rw [if_neg hroot, if_pos habsent]
        exact liftedFunction_analytic_transport hraw
          (fun _ => by
            simpa [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction] using
              (analyticOnNhd_const : AnalyticOnNhd ℂ
                (fun _ : ComplexSpace (n + k) => (0 : ℂ)) Set.univ)) r
      · by_cases hlast : (j.castSucc : Fin (m + 1)) = Fin.last m
        · have hraw : mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
              X.prefixRaw sign ⟨j.castSucc, α⟩ =
              ordinaryCoefficientLift
                (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array sign).coeff
                  (exponentOfCoordinates m (leafExponent ⟨j.castSucc, α⟩ hlast)))) (FlagLift F) := by
            unfold mixedRaw
            rw [if_neg hroot, if_neg habsent, dif_pos hlast]
          exact liftedFunction_analytic_transport hraw
            (fun _ => by
              simpa [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction] using
                (analyticOnNhd_comp_complexOrdinaryPart
                  (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array sign).coeff
                    (exponentOfCoordinates m
                      (leafExponent ⟨j.castSucc, α⟩ hlast)))).analytic)) r
        · have hraw : mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
              X.prefixRaw sign ⟨j.castSucc, α⟩ = X.prefixRaw sign ⟨j.castSucc, α⟩ := by
            unfold mixedRaw
            rw [if_neg hroot, if_neg habsent, dif_neg hlast]
          have hle : j.val ≤ X.lead.val ∨ X.binLimit ≤ j.val ∨ ¬ (0 ≤ X.charge α) := by
            rcases h with hw | hneg
            · by_cases h1 : j.val ≤ X.lead.val
              · exact Or.inl h1
              · by_cases h2 : X.binLimit ≤ j.val
                · exact Or.inr (Or.inl h2)
                · exfalso
                  exact hw ⟨by omega, habsent, not_le.mp h1, not_le.mp h2⟩
            · exact Or.inr (Or.inr hneg)
          exact liftedFunction_analytic_transport hraw
            (X.prefixRaw_analytic_of_branches sign ⟨j.castSucc, α⟩ hle) r
  change ∀ r, AnalyticOnNhd ℂ
    (((mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw
      sign ⟨j.castSucc, α⟩).value r))
    (((mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw
      sign ⟨j.castSucc, α⟩).domain r))
  exact hmain

end MixedWeightedChart

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

/-- On the annulus `p` the bin-weighted value is the extraction of the bin below plus the two
adjacent bin differences, weighted by the tail sums of the partition. -/
private theorem weightedValue_eq_diff (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (p : ℤ) {x : ComplexSpace (n + k)} (hx : x ∈ X.binAnnulus p)
    (h₁ : x ∈ (X.rawPres ν hν s (p - 1)).extractDomain j)
    (h₂ : x ∈ (X.rawPres ν hν s p).extractDomain j)
    (h₃ : x ∈ (X.rawPres ν hν s (p + 1)).extractDomain j) :
    X.weightedValue ν hν s j hj α x =
      (X.rawPres ν hν s (p - 1)).extract j hj α x +
        (((X.weight p x : ℝ) : ℂ) + ((X.weight (p + 1) x : ℝ) : ℂ)) *
            ((X.rawPres ν hν s p).extract j hj α x -
              (X.rawPres ν hν s (p - 1)).extract j hj α x) +
          ((X.weight (p + 1) x : ℝ) : ℂ) *
            ((X.rawPres ν hν s (p + 1)).extract j hj α x -
              (X.rawPres ν hν s p).extract j hj α x) := by
  classical
  have hmem : binModulus X.extension X.binNode x ∈ binOpen p := hx.2
  have hpos : 0 < binModulus X.extension X.binNode x :=
    lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hmem.1
  have hsum : ∑ᶠ q : ℤ, X.weight q x = 1 := X.finsum_weight hpos
  have hsupp : Function.support (fun q : ℤ => X.weight q x) ⊆ ({p - 1, p, p + 1} : Finset ℤ) := by
    intro q hq
    by_contra hq'
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq'
    have hfar : q < p - 1 ∨ p + 1 < q := by omega
    exact hq (by simpa [MixedWeightedChart.weight] using binWeight_eq_zero_of_far hmem hfar)
  have hsum3 : ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), X.weight q x = 1 := by
    rw [← finsum_eq_sum_of_support_subset (fun q : ℤ => X.weight q x) hsupp]
    exact hsum
  rw [X.weightedValue_eq_sum ν hν s j hj α p hx]
  rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega),
      Finset.sum_singleton] at hsum3 ⊢
  have hψ : ((X.weight (p - 1) x : ℝ) : ℂ)
      = 1 - ((X.weight p x : ℝ) : ℂ) - ((X.weight (p + 1) x : ℝ) : ℂ) := by
    have hcast : (1 : ℂ) = ((X.weight (p - 1) x : ℝ) : ℂ) + ((X.weight p x : ℝ) : ℂ) +
        ((X.weight (p + 1) x : ℝ) : ℂ) := by
      have h : ((X.weight (p - 1) x + X.weight p x + X.weight (p + 1) x : ℝ) : ℂ) = 1 := by
        rw [show X.weight (p - 1) x + X.weight p x + X.weight (p + 1) x = 1 from by
          rw [← hsum3]; ring]
        norm_num
      rw [← h]
      push_cast
      ring
    rw [hcast]
    ring
  rw [hψ]
  ring

/-- The anti-Cauchy–Riemann defect of a requested raw label that is not a weighted band of
nonnegative charge vanishes identically on its domain in the band room: the raw function has holomorphic
representatives there. -/
private theorem raw_defect_zero_of_not_weighted
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hmem : (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (h : ¬ X.LabelWeighted array sign j α ∨ ¬ (0 ≤ X.charge α))
    (i : ι) (w : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (admitted : z ∈ (E' i).domain sign ⟨j.castSucc, α⟩) :
    liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z = 0 := by
  let U := ((T.test i).geometry.room sign j).domain ∩ (E' i).domain sign ⟨j.castSucc, α⟩
  have opened : IsOpen U := ((T.test i).geometry.room sign j).isOpen_domain.inter
    ((E' i).domain_open _ _)
  exact Hilbert16.TerminalAtlas.InitialChartData.holomorphicLifted_defect_zero
    ((E' i).raw sign ⟨j.castSucc, α⟩) (X.raw_analytic_of_not_weighted array sign j α h)
    U opened Set.inter_subset_right
    (fun y hy => Hilbert16.TerminalAtlas.InitialChartData.band_input_analytic
      (T.test i) sign j y hy.1) w direction ⟨hz, admitted⟩

/-- The conclusion of `defectBound` on the requested labels that are not weighted bands of
nonnegative charge: their defect vanishes, so any positive constant and any threshold serve. -/
private theorem defectBound_of_holomorphic (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        (¬ X.LabelWeighted array sign j α ∨ ¬ (0 ≤ X.charge α)) →
        ∀ w ∈ (X.plan array R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
            match X.sourceMechanism j.val with
            | none => 0
            | some (node, cos) => K * Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z))) := by
  classical
  refine ⟨1, one_pos, ⟨1, ⟨[]⟩, ?_, ?_⟩⟩
  · intro e he
    exact absurd he (by simp)
  · intro K H hK _ i sign j α hmem h w hw direction z hz admitted _hready
    have hzero := X.raw_defect_zero_of_not_weighted array R' T E' hmem h i w direction hz admitted
    rw [hzero, norm_zero]
    split
    · exact le_rfl
    · exact mul_nonneg (by linarith) (Real.exp_pos _).le

end MixedWeightedChart

/- Proof sketch. Holomorphic central/final/absent/terminal branches have zero defect. For a weighted branch, work on an annulus
p with three active bins. Subtract one bin extraction using `finsum_weight=1`; its independent and path defects
vanish. Every remaining term is a derivative of a smooth bin weight times a jet of a neighbouring-bin difference;
use the differentiated `neighbour_close`, `weight_jet_bound`, `jet_mul_bound`, and `point_motion`. For differences
p-1 to p+1 use two adjacent differences. `far_bins` makes all active bins exceed the finitely many p0 thresholds.
The polynomial factors in scales and pole losses are absorbed by the mechanism cost: before min(n,k), use the
cosine cost and the logarithmic tie; after k use the simple cost. At most 280 proof lines; combine the finite
labels and derivative words by minima of positive precisions. On the leading band `neighbour_close` asks
`Re Z_l ≤ Kr (Kr + Re R)` at the test input (`l` the cosine node, `R` the other clock). Use
`X.source_cos_clock` for the actual primary expression, its positive leading coefficient `c_l`, its vanishing earlier
coefficients and its reserve within `X.extraWeight`. The existing plan floor and `hrooms` supply the side-weight and
room premises of `chart_primary_dominance`; `sourceMechanism_spec` gives `j ≤ l`. Bound the ordinary clock part by
`B` on the inner chart ball and put `a = 2 / c_l`. Choose `Kr ≥ max 1 (max a B)` BEFORE calling `neighbour_close`:
retained positivity gives `Re R + B ≥ 0`, so dominance yields
`Re Z_l ≤ a (Re R + B) ≤ Kr (Re R + Kr)`. The box premise holds by `plan_chartControlled`'s first clause. Combine
only the finitely requested labels and words after these choices; do not choose `Kr` after the neighbour decay rate.
Source: `08-mixed.tex:105–127,111–117,1185–1222`. -/
/-- Differentiated defects have the precision of neighbouring frozen cutoffs.
Source: `08-mixed.tex:707–768,1041–1071,1185–1222`. -/
theorem MixedWeightedChart.defectBound (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hT : T.Covers (X.plan array R').comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (X.plan array R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        ∀ w ∈ (X.plan array R').working.derivatives, ∀ direction,
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
            match X.sourceMechanism j.val with
            | none => 0
            | some (node, cos) => K * Real.exp (-(c₀ * mechanismCost X.extension node cos ((T.test i).input z))) := by
  exact MixedWeightedChart.DefectBoundAux.assemble X array R' T hrooms seed E' hE
    (fun i sign j α hmem hbad w direction z hz admitted =>
      X.raw_defect_zero_of_not_weighted array R' T E' hmem hbad i w direction hz admitted)

end Hilbert16.MixedLayers
