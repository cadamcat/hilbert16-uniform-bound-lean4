import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.RootCoupledGrowth
import Hilbert16.Separation.SourceGeometry
/-!
The coupled growth bound past the first band, reduced to the replaced inner
bands.

Above the entering collar of the outer band the coupled function is the raw
outer packet, with an empty normalization, and the coupled rate is the outer
determination's scale. There the raw growth, side and safe-column estimates are
the coupled ones. The outer fringe lies entirely above the entering collar.
What remains is the bound on the replaced inner bands, recorded in
`CoupledInnerGrowth`; it is the maximum-principle step of the source.
Source: 03-separation.tex:270–294, 435–500.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The propagated bound on the replaced inner bands: every point of the
coupled domain outside the pure outer piece, together with the safe-column
improvement there on a column that is also safe for the raw packets. Each
member is estimated from its window start moved by the backstep.
Source: 03-separation.tex:91–112,450–500. -/
structure CoupledInnerGrowth (G : CoupledFamily A E p ell) where
  constant : ℝ
  constant_positive : 0 < constant
  raw_constant_le : G.bounds.constant ≤ constant
  backstep : ℝ
  backstep_nonnegative : 0 ≤ backstep
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  source_ready : ∀ i u, threshold.Ready (A.test i).path u →
    G.bounds.threshold.Ready (A.test i).path u
  growth : ∀ i sign z, (A.test i).workingAnchor - R.backstep + backstep ≤ z.re →
    z ∈ coupledDomain (A.test i).geometry sign p →
    z ∉ coupledInterior (A.test i).geometry sign p p →
    threshold.Ready (A.test i).path z.re →
    logPlusNorm ((G.packet i sign).value z) ≤
      constant * ((G.packet i sign).rate p z).re +
        constant * (A.test i).path.enteringExceptional p
  safe_columns : ∀ i a, (A.test i).workingAnchor - R.backstep + backstep ≤ a →
    (∀ sign j, ((A.test i).geometry.room sign j).start < a) →
    (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), threshold.Ready (A.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength),
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u ∧
      ∀ sign z, z ∈ coupledDomain (A.test i).geometry sign p → z.re = u →
        z ∉ coupledInterior (A.test i).geometry sign p p →
        threshold.Ready (A.test i).path z.re →
        logPlusNorm ((G.packet i sign).value z) ≤
          constant * ((G.packet i sign).rate p z).re

/-- On the pure outer piece the coupled value is the raw outer packet. -/
theorem coupled_value_eq_raw_outer (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) {z : ℂ}
    (hint : z ∈ coupledInterior (A.test i).geometry sign p p)
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    (G.packet i sign).value z =
      ((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  rw [(G.packet i sign).interior_identity p le_rfl z hint hz hwin]
  have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
    ⟨hint.1, (coupledDomain_below_outer_side _ hz).le⟩
  exact rootGrowth_outer_formula_jet_nil (E i) sign p ell
    ((G.packet i sign).piece p le_rfl)
    ⟨hint.1, (G.packet i sign).piece_domain p le_rfl z ⟨hbelow, hwin⟩
      (fun h => absurd h (lt_irrefl p))⟩

/-- On the pure outer piece the coupled outer rate is the outer scale. -/
theorem coupled_rate_eq_scale_outer (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) {z : ℂ}
    (hint : z ∈ coupledInterior (A.test i).geometry sign p p)
    (hz : z ∈ coupledDomain (A.test i).geometry sign p) :
    (G.packet i sign).rate p z = ((A.test i).geometry.determination sign p).scale p z :=
  (G.packet i sign).rate_piece p le_rfl p z le_rfl hint hz

/-- The outer fringe lies above the entering collar, hence in the pure outer
piece. Source: 02-flags.tex:581–634 (nested contours). -/
theorem mem_coupledInterior_outer_of_fringe {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) {z : ℂ} (hz : z ∈ (geom.room sign p).fringe) :
    z ∈ coupledInterior geom sign p p := by
  refine ⟨hz.1, fun hp0 => ?_, fun h => absurd h (lt_irrefl p)⟩
  have hstart : geom.commonStart < z.re := by
    have := hz.1.1
    rwa [geom.common_start sign p] at this
  let q : Fin m := ⟨p.val - 1, by omega⟩
  have hq : q.val + 1 < m := by simp only [q]; omega
  have hnest := geom.contours_nested sign q hq z.re hstart
  have hqp : (⟨q.val + 1, hq⟩ : Fin m) = p := Fin.ext (by simp only [q]; omega)
  rw [hqp] at hnest
  have hqstart : (geom.room sign q).start < z.re := by
    rw [geom.common_start sign q]; exact hstart
  have hord := (geom.room sign q).ordered z.re hqstart
  have hside := (geom.room sign q).side_positive z.re hqstart
  have hfringe := hz.2.1
  change (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re <
    signedHeight sign z
  linarith [hord.2.1]

/-- The outer scale has positive real part on the outer room. -/
theorem outer_scale_re_nonneg {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (geom.room sign j).domain) :
    0 ≤ ((geom.determination sign j).scale j z).re := by
  have hbuf := geom.retained_buffer sign j j z le_rfl hz
  have href := geom.reference_positive sign j j z.re hz.1
  have hpos : 0 < P.scale j z.re / (1 + P.referenceLog j z.re) ^ geom.bufferPower := by
    apply div_pos (Real.exp_pos _)
    exact pow_pos (by linarith) _
  linarith

/-- The entering exceptional constant is nonnegative. -/
theorem enteringExceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      exact Real.log_nonneg (by linarith [P.uncapped_positive _ x hx])
  · exact le_rfl

/-- Assembly: the raw outer piece and the inner bound give the coupled growth
bound past the first band. -/
theorem coupledGrowth_within_of_inner (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (H : CoupledInnerGrowth G) :
    ∃ g : CoupledGrowth G, g.backstep = H.backstep := by
  have hlabel : ∀ sign, (sign, (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m)) ∈
      R.labels := fun sign => Q.raw_labels sign p le_rfl
  have hK := H.raw_constant_le
  refine ⟨{
    constant := H.constant
    constant_positive := H.constant_positive
    backstep := H.backstep
    backstep_nonnegative := H.backstep_nonnegative
    threshold := H.threshold
    threshold_expressions := H.threshold_expressions
    source_ready := H.source_ready
    growth := ?_
    side_growth := ?_
    safe_columns := ?_ }, rfl⟩
  · intro i sign z hstart hz hready
    by_cases hint : z ∈ coupledInterior (A.test i).geometry sign p p
    · have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
        ⟨by linarith [H.backstep_nonnegative], H.source_ready i z.re hready⟩
      have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
        ⟨hint.1, (coupledDomain_below_outer_side _ hz).le⟩
      rw [coupled_value_eq_raw_outer G i sign hint hz hwin,
        coupled_rate_eq_scale_outer G i sign hint hz]
      have hraw := G.bounds.raw_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
        ⟨⟨hbelow, hwin⟩, Or.inl ⟨p, _, rfl, hlabel sign, hbelow⟩⟩
      have h1 := outer_scale_re_nonneg (A.test i).geometry sign p hint.1
      have h2 := enteringExceptional_nonneg (A.test i).path p
      nlinarith
    · exact H.growth i sign z hstart hz hint hready
  · intro i sign z hstart hz hfringe hready
    have hint := mem_coupledInterior_outer_of_fringe (A.test i).geometry sign hfringe
    have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
      ⟨by linarith [H.backstep_nonnegative], H.source_ready i z.re hready⟩
    rw [coupled_value_eq_raw_outer G i sign hint hz hwin,
      coupled_rate_eq_scale_outer G i sign hint hz]
    have hraw := G.bounds.side_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨hfringe, hwin⟩
      (Or.inl ⟨p, _, rfl, hlabel sign, BandRoom.fringe_subset_belowSide _ hfringe⟩)
    have h1 := outer_scale_re_nonneg (A.test i).geometry sign p hint.1
    nlinarith
  · intro i a hstart hrooms hready
    obtain ⟨u, hu, hsafe, hinner⟩ := H.safe_columns i a hstart hrooms hready
    refine ⟨u, hu, fun sign z hz hre hready' => ?_⟩
    by_cases hint : z ∈ coupledInterior (A.test i).geometry sign p p
    · have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
        ⟨by linarith [H.backstep_nonnegative, hu.1], H.source_ready i z.re hready'⟩
      have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
        ⟨hint.1, (coupledDomain_below_outer_side _ hz).le⟩
      rw [coupled_value_eq_raw_outer G i sign hint hz hwin,
        coupled_rate_eq_scale_outer G i sign hint hz]
      have hraw := hsafe.growth sign p (prefixCoefficients ell p) [] Q.zeroth z
        hbelow hre hwin (Or.inl ⟨p, _, rfl, hlabel sign, hbelow⟩)
      have h1 := outer_scale_re_nonneg (A.test i).geometry sign p hint.1
      nlinarith
    · exact hinner sign z hz hre hint hready'

/-- `coupledGrowth_within_of_inner` without the value of the backstep. -/
theorem coupledGrowth_of_inner (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (H : CoupledInnerGrowth G) :
    Nonempty (CoupledGrowth G) := by
  obtain ⟨g, -⟩ := coupledGrowth_within_of_inner G Q H
  exact ⟨g⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.coupledGrowth_of_inner
#print axioms Hilbert16.Separation.coupledGrowth_within_of_inner
