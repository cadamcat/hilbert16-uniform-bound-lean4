import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.ProxyPhaseStrip
import Hilbert16.Separation.RawLogGluing
/-!
The preceding fringe lies in the pure outer coupled piece. Its value is
exactly the selected raw packet, since the outer normalization is empty.
The original fringe width also places large-slope targets in the central
region of the current proxy logarithm. Source: §3, lines 901–981.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem formula_eval_sum
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simpa only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons] using congrArg (fun y => f.eval v x + y) ih

private theorem formula_eval_normalization_zero
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j (0 : Space m)).eval v x = 1 := by
  simp [PacketFormula.normalization, PacketFormula.eval, formula_eval_sum,
    List.map_ofFn, List.sum_ofFn]

private theorem liftedEvaluation_jet_nil_of_representative
    {s : ℕ} {g : LiftedFunction Tag s} {D : Set ℂ} {input : ℂ → ComplexSpace s}
    (V : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (r : g.Representative) (hr : input z ∈ g.domain r) (hlift : g.tag r = V.lift) :
    V.jet [] z = g.value r (input z) := by
  obtain ⟨W, r', _, hW, hlift', hlocal⟩ := V.locally_represented z hz
  obtain ⟨hr', hjet⟩ := hlocal z ⟨hW, hz⟩
  exact (hjet []).trans (g.overlap r' r (hlift'.trans hlift.symm) ⟨hr', hr⟩)

/-- The outer normalized formula is the actual selected raw packet,
as evaluated in compatible local ambient representatives. -/
theorem outer_formula_jet_nil_eq_raw {T : PacketTest F n b R}
    (evaluation : PacketEvaluation C T) (sign : Bool) (p : Fin m) (ell : Space m)
    {D : Set ℂ} (V : FormulaEvaluation evaluation (coupledFormula sign p p ell) D)
    {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (evaluation.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  let atom : PacketAtom C := .raw sign ⟨p.castSucc, prefixCoefficients ell p⟩
  have hatom : atom ∈ (coupledFormula sign p p ell).atoms := by
    simp [atom, coupledFormula, PacketFormula.atoms]
  obtain ⟨W, v, _, hW, hreps, _, hjet⟩ := V.local_formula z hz
  obtain ⟨r, htag, hdomain, heq⟩ := hreps atom hatom
  have hzero : (fun l : Fin m => if p ≤ l ∧ l < p then ell l else 0) = (0 : Space m) := by
    funext l
    have hnot : ¬ (p ≤ l ∧ l < p) := fun h => (not_lt_of_ge h.1) h.2
    simp [hnot]
  have hnormalization :
      (PacketFormula.normalization sign p
        (fun l : Fin m => if p ≤ l ∧ l < p then ell l else 0)).eval v (T.input z) = 1 := by
    rw [hzero]
    exact formula_eval_normalization_zero v sign p (T.input z)
  calc
    V.jet [] z = (coupledFormula sign p p ell).eval v (T.input z) := hjet []
    _ = v atom (T.input z) := by
      change v atom (T.input z) * _ = _
      rw [hnormalization, mul_one]
    _ = atom.function.value r (T.input z) := heq hW
    _ = _ := (liftedEvaluation_jet_nil_of_representative (atom.evaluation evaluation)
      (V.atom_domains atom hatom hz) r (hdomain hW) htag).symm

/-- Every requested preceding-fringe target lies in the original pure
outer piece, strictly above its entering collar. -/
theorem precedingFringeTargets_mem_outer_interior (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp) :
    z ∈ coupledInterior (A.test i).geometry sign p p := by
  have hnext : (previousLevel p hp).val + 1 < m := by
    dsimp only [previousLevel]
    omega
  have hindex : (⟨(previousLevel p hp).val + 1, hnext⟩ : Fin m) = p := by
    apply Fin.ext
    dsimp only [previousLevel]
    omega
  have hband := (A.test i).geometry.fringe_overlap sign (previousLevel p hp) hnext hz.2.1
  rw [hindex] at hband
  refine ⟨hband, ?_, ?_⟩
  · intro hp'
    exact hz.2.2
  · exact fun h => (lt_irrefl p h).elim

/-- On the requested preceding fringe in the forward window the proxy family's value
is exactly the original raw packet at the selected prefix. -/
theorem proxyValue_eq_raw_on_precedingFringe (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    B.value i z = ((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  have hint := precedingFringeTargets_mem_outer_interior B hp hz
  have hzc := (B.narrowing i).coupled_subset sign hz.1
  rw [B.value_on i sign hz.1, (G.packet i sign).interior_identity p le_rfl z hint hzc hwin]
  have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
    ⟨hint.1, (coupledClosedInterior_below_own_side (A.test i).geometry le_rfl
      (coupledInterior_subset_closedInterior _ _ _ _ hint) hzc).le⟩
  exact outer_formula_jet_nil_eq_raw (E i) sign p ell ((G.packet i sign).piece p le_rfl)
    ⟨hint.1, (G.packet i sign).piece_domain p le_rfl z ⟨hbelow, hwin⟩
      (fun h => absurd h (lt_irrefl p))⟩

/-- The supplied bounded-slope suppression already controls the actual
raw target, with unchanged common constants and threshold. -/
theorem exists_bounded_slope_raw_suppression (B : CoupledProxyFamily G)
    (bounded : BoundedSlopeSuppression G B) {M : ℝ} (hM : 0 < M) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        precedingSlope (A.test i).path p hp z.re ≤ M →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨K, c, hK, hc, far, hbound⟩ := bounded.fringe M hM
  refine ⟨K, c, hK, hc, far, ?_⟩
  intro i sign hp z hz hanchor hready hslope
  rw [← proxyValue_eq_raw_on_precedingFringe B hp hz
    ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, far.packet_ready i z.re hready⟩]
  exact hbound i sign hp z hz hanchor hready hslope

/-- Small absolute errors and a large preceding rate ratio make every
preceding-fringe target central for the current logarithm. -/
theorem precedingFringeTargets_central_of_large_slope (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp)
    (hgeometry : (A.test i).geometry.error.value z.re ≤ 1)
    (hproxy : B.error.value z.re ≤ Real.pi / 8)
    (hslope : max 1 (16 * A.commonBound / Real.pi) ≤
      precedingSlope (A.test i).path p hp z.re) :
    z ∈ centralCoupledTargets B i := by
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hpRate := rate_pos_of_proxy_mem B p hdom
  have hprevRate := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hwidth := (A.test i).geometry.angular_width sign (previousLevel p hp) z hz.2.1.1
  have hwidthmul : |z.im| * (A.test i).path.rate (previousLevel p hp) z.re ≤ A.commonBound :=
    ((le_div_iff₀ hprevRate).mp hwidth).trans (A.geometry_bound i)
  let M := max 1 (16 * A.commonBound / Real.pi)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hratio := (le_div_iff₀ hpRate).mp hslope
  dsimp only [precedingSlope, precedingGapSpeed] at hratio
  have hangle : M * (|z.im| * (A.test i).path.rate p z.re) ≤ A.commonBound := by
    have h := mul_le_mul_of_nonneg_left hratio (abs_nonneg z.im)
    have hnonneg := mul_nonneg (abs_nonneg z.im) hpRate.le
    dsimp only [M]
    nlinarith only [h, hwidthmul, hnonneg]
  have hconstant : A.commonBound / M ≤ Real.pi / 16 := by
    have h := (div_le_iff₀ Real.pi_pos).mp (le_max_right 1 (16 * A.commonBound / Real.pi))
    apply (div_le_iff₀ hM).mpr
    dsimp only [M]
    nlinarith only [h]
  have htheta : |z.im| * (A.test i).path.rate p z.re ≤ Real.pi / 16 :=
    ((le_div_iff₀ hM).mpr (by simpa only [mul_comm] using hangle)).trans hconstant
  have happrox := proxy_logarithm_angular_imaginary B le_rfl hdom hgeometry
  have htriangle : |(B.logarithm i p z).im| ≤
      |(B.logarithm i p z).im - z.im * (A.test i).path.rate p z.re| +
        |z.im| * (A.test i).path.rate p z.re := by
    calc
      _ = |((B.logarithm i p z).im - z.im * (A.test i).path.rate p z.re) +
          z.im * (A.test i).path.rate p z.re| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hpRate])
  have hpaid := mul_le_mul_of_nonneg_right hgeometry
    (mul_nonneg (abs_nonneg z.im) hpRate.le)
  refine ⟨hdom, ?_⟩
  nlinarith only [happrox, htriangle, hpaid, htheta, hproxy]

/-- One common numerical threshold supplies central admission of all
large-slope preceding-fringe targets, preserving any prescribed base. -/
theorem exists_precedingFringe_central_threshold (B : CoupledProxyFamily G)
    (base : CoupledFarThreshold G) :
    ∃ M : ℝ, 0 < M ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re → z ∈ centralCoupledTargets B i := by
  obtain ⟨geometryFar, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height base zero_lt_one
  have hpi : 0 < Real.pi / 8 := div_pos Real.pi_pos (by norm_num)
  obtain ⟨U, hU⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds hpi))
  obtain ⟨far, hgeometryReady, hfloor⟩ := exists_coupled_threshold_real_floor geometryFar U
  refine ⟨max 1 (16 * A.commonBound / Real.pi), zero_lt_one.trans_le (le_max_left _ _),
    far, fun i u h => hbase i u (hgeometryReady i u h), ?_⟩
  intro i sign hp z hz hready hslope
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hstart := (A.test i).geometry.path_start.trans_lt (original_commonStart_lt_of_proxy_mem B hdom)
  apply precedingFringeTargets_central_of_large_slope B hp hz
    (hgeometry i z.re (hgeometryReady i z.re hready)
      (original_commonStart_lt_of_proxy_mem B hdom)).1 ?_ hslope
  exact (hU z.re (hfloor i z.re hstart.le hready).le).le

/-- The supplied central large-slope bound applies to the actual raw
packet throughout the preceding fringe. This retains its smaller
double-exponential scale before the rectangle upgrade. -/
theorem exists_large_slope_raw_suppression (B : CoupledProxyFamily G)
    (central : LargeSlopeCentralSuppression G B) :
    ∃ M : ℝ, 0 < M ∧ ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          Real.exp (-Real.exp
            (central.precision * (A.test i).path.referenceLog (previousLevel p hp) z.re)) := by
  obtain ⟨M, hM, far, hready, hcentral⟩ := exists_precedingFringe_central_threshold B central.far
  refine ⟨max M central.slopeThreshold, hM.trans_le (le_max_left _ _), far, ?_⟩
  intro i sign hp z hz hanchor hfar hslope
  rw [← proxyValue_eq_raw_on_precedingFringe B hp hz
    ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, far.packet_ready i z.re hfar⟩]
  exact central.bound i hp z (hcentral i sign hp z hz hfar ((le_max_left _ _).trans hslope))
    hanchor (hready i z.re hfar) ((le_max_right _ _).trans hslope)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.outer_formula_jet_nil_eq_raw
#print axioms Hilbert16.Separation.precedingFringeTargets_mem_outer_interior
#print axioms Hilbert16.Separation.proxyValue_eq_raw_on_precedingFringe
#print axioms Hilbert16.Separation.exists_bounded_slope_raw_suppression
#print axioms Hilbert16.Separation.precedingFringeTargets_central_of_large_slope
#print axioms Hilbert16.Separation.exists_precedingFringe_central_threshold
#print axioms Hilbert16.Separation.exists_large_slope_raw_suppression
