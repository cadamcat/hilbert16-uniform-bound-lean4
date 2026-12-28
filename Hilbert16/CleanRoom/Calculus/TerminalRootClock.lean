import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GoodCollarMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalReplyClock
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootEvaluation
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootGeometry
import Hilbert16.RootTargets.RootOverlap
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootWidths
import Hilbert16.Separation.FirstLeafFamiliesPackage
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.UniformCouplingOfExact
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The uniform root coupling on the selected bounds

The first band's domain, widths and collar margins are read directly on
the selected response. The coupled threshold is exactly the threshold of
those bounds, so it has the clock allowance of the actual response.
Source: `03-separation.tex:91–112,174–205,270–294,1211–1224,1335–1354`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs
open Hilbert16.PackageProofs.FirstLeafTargetFamilies
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The first-band geometry estimates are used after each room starts. The
first-band data can therefore keep the selected packet bounds verbatim.
See `03-separation.tex:91–112,174–205,1211–1224,1335–1354`. -/
theorem family_first_band_uniform_on_bounds {D : PacketData C} {R'' : PacketRequest m n k b}
    (S₁ : ControlledHistoryFamily D R'')
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R''.labels)
    (hzeroth : [] ∈ R''.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R''.derivatives)
    (hsideweight : Hilbert16.RootTargets.leadingSideWeight F ≤ R''.minimumSideWeight)
    (hjetorder : 2 ≤ R''.jetOrder) : Nonempty (Hilbert16.RootTargets.FirstBandUniformData S₁.family S₁.evaluation S₁.bounds) := by
  classical
  have hroom : ∀ i u, (S₁.family.test i).geometry.commonStart < u →
      ∀ sign j, ((S₁.family.test i).geometry.room sign j).start < u := by
    intro i u hstart sign j
    rwa [(S₁.family.test i).geometry.common_start]
  -- One positive epsilon for the collar power.
  let ε0 : ℝ := (Finset.univ : Finset (Fin m)).inf'
    ⟨C.firstBand, Finset.mem_univ _⟩ S₁.geometry.epsilon
  have hεpos : 0 < ε0 :=
    (Finset.lt_inf'_iff _).mpr fun j _hj => S₁.geometry.epsilon_positive j
  have hsidePower := Hilbert16.RootTargets.exists_side_width_power (F := F)
    (Bpow := S₁.geometry.bufferPower) (C := S₁.family.commonBound)
  let Ws : ℕ := Classical.choose hsidePower
  have hWs : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ S₁.family.commonBound →
      G.bufferPower ≤ S₁.geometry.bufferPower →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Ws * P.rate j u) ≤
          (G.room sign j).sideWidth u :=
    Classical.choose_spec hsidePower
  have hcollarPower := Hilbert16.RootTargets.exists_collar_width_power_uniform (F := F)
    (C := S₁.family.commonBound) (ε0 := ε0) (Ppow := S₁.geometry.polylogPower)
    S₁.family.commonBound_positive hεpos
  let Wc : ℕ := Classical.choose hcollarPower
  have hWc : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ S₁.family.commonBound →
      G.polylogPower ≤ S₁.geometry.polylogPower →
      (∀ j, ε0 ≤ G.epsilon j) →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Wc * P.rate j u) ≤
          (G.room sign j).collarWidth u :=
    Classical.choose_spec hcollarPower
  refine ⟨{
    raw_root := hlabel
    zeroth := hzeroth
    first := hfirst
    polylogPower := S₁.geometry.polylogPower
    polylog_bound := S₁.geometry.polylog_bound
    bufferPower := S₁.geometry.bufferPower
    buffer_bound := S₁.geometry.buffer_bound
    sideWeight := S₁.geometry.sideWeight
    side_weight_bound := S₁.geometry.side_weight_bound
    leading_buffer := fun i r child hfree hlt hpos hzero =>
      Hilbert16.RootTargets.leading_buffer_of_sideWeight F
        (S₁.family.test i).geometry
        (hsideweight.trans (S₁.family.test i).side_weight_guard)
        r child hfree hlt hpos hzero
    epsilon := S₁.geometry.epsilon
    epsilon_positive := S₁.geometry.epsilon_positive
    epsilon_fixed := S₁.geometry.epsilon_fixed
    second_order := fun i =>
      (le_trans hjetorder (Nat.le_add_right _ _)).trans
        (S₁.family.test i).geometry_order
    widthPower := max Ws Wc
    room_widths := by
      intro i sign j u hstart _
      have hstartRoom := hroom i u hstart sign j
      have hside := hWs (S₁.family.test i).geometry (S₁.family.geometry_bound i)
        (S₁.geometry.buffer_bound i) sign j u hstartRoom
      have hεle : ∀ j', ε0 ≤ (S₁.family.test i).geometry.epsilon j' := by
        intro j'
        rw [S₁.geometry.epsilon_fixed i j']
        exact Finset.inf'_le S₁.geometry.epsilon (Finset.mem_univ j')
      have hcollar := hWc (S₁.family.test i).geometry (S₁.family.geometry_bound i)
        (S₁.geometry.polylog_bound i) hεle sign j u hstartRoom
      have href : 1 < (S₁.family.test i).path.referenceLog j u :=
        (S₁.family.test i).geometry.reference_positive sign j j u hstartRoom
      have hbase : (1 : ℝ) ≤ 1 + (S₁.family.test i).path.referenceLog j u := by linarith
      have hrate : 0 < (S₁.family.test i).path.rate j u :=
        (S₁.family.test i).geometry.rates_positive sign j u hstartRoom
      exact ⟨Hilbert16.RootTargets.one_div_reference_antitone (P := (S₁.family.test i).path) hbase hrate
          (le_max_left _ _) hside,
        Hilbert16.RootTargets.one_div_reference_antitone (P := (S₁.family.test i).path) hbase hrate
          (le_max_right _ _) hcollar⟩
    marginConstant := S₁.family.commonBound
    marginConstant_positive := S₁.family.commonBound_positive
    side_margin := by
      intro i sign j u hstart _
      exact controlled_good_collar_margin S₁.family S₁.geometry.epsilon
        S₁.geometry.epsilon_fixed i sign j u (hroom i u hstart sign j)
  }⟩

/-- The family-level first-band coupling with coefficients `ell` and its control.
Source: 03-separation.tex:270–294,1211–1224,1335–1354. -/
theorem root_family_coupling_on_bounds_with_seam {D : PacketData C} {R'' : PacketRequest m n k b}
    {ell : Space m} (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R'')
    (B' : DifferentiatedPacketBounds S₁.family S₁.evaluation)
    (U : Hilbert16.RootTargets.FirstBandUniformData S₁.family S₁.evaluation B')
    (hweight : 2 + ∑ j : Fin m, |ell j| ≤ R''.minimumSideWeight) :
    ∃ G : CoupledFamily S₁.family S₁.evaluation C.firstBand ell,
      G.bounds = B' ∧ G.sourcePrecision = 1 ∧ (∀ i sign, (G.packet i sign).joinPrecision = 1) ∧
      ∃ Q : CoupledQuantitativeControl G, Q.far.threshold = B'.threshold := by
  let A := S₁.family
  let E := S₁.evaluation
  let G : CoupledFamily A E C.firstBand ell := {
    bounds := B'
    packet := fun i sign => by
      let Ev := Hilbert16.RootTargets.rootCoupledFormulaEvaluationOn (E i) sign C.firstBand_zero ell
      have hcover := Hilbert16.RootTargets.root_cover_of_bounds B' C.firstBand_zero U.raw_root i sign
      have hdom : ∀ z ∈ coupledDomain (A.test i).geometry sign C.firstBand,
          (A.test i).InWindow B'.threshold z.re → z ∈ (E i).domain sign (PacketLabel.root m) := by
        intro z hz hw
        rw [Hilbert16.RootTargets.coupledDomain_eq_below_side (A.test i).geometry sign
          C.firstBand_zero] at hz
        exact hcover z ⟨⟨hz.1, hz.2.le⟩, hw⟩
      have hjet : ∀ z, Ev.jet [] z = ((E i).raw sign (PacketLabel.root m)).jet [] z := by
        intro z
        rw [Hilbert16.RootTargets.rootCoupledFormulaEvaluationOn_jet,
          Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell]
      refine {
        normalization_dominance := hweight.trans ((A.test i).side_weight_guard)
        piece := fun j hj =>
          Eq.ndrec (motive := fun q : Fin m =>
            FormulaEvaluation (E i) (coupledFormula sign q C.firstBand ell)
              (((A.test i).geometry.room sign q).domain ∩
                (E i).domain sign ⟨q.castSucc, prefixCoefficients ell q⟩))
            Ev (Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj).symm
        piece_domain := by
          intro j hj z hz _
          have heq : j = C.firstBand := Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj
          rw [heq] at hz ⊢
          rw [Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell]
          exact hcover z hz
        value := Hilbert16.RootTargets.rootValue (E i)
        smooth := fun z hz hw =>
          ((Hilbert16.RootTargets.rootValue_analyticAt (E i) C.firstBand_zero hz
            (hdom z hz hw)).restrictScalars (𝕜 := ℝ)).contDiffAt
        central_holomorphic := fun z hz hw =>
          Hilbert16.RootTargets.rootValue_analyticAt (E i) C.firstBand_zero hz.2 (hdom z hz.2 hw)
        interior_identity := by
          intro j hj z _ hz hw
          rw [Hilbert16.RootTargets.formulaEvaluation_jet_of_index_on ell
            (Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj) Ev [] z]
          exact (Hilbert16.RootTargets.rootValue_eq (E i) (hdom z hz hw)).trans (hjet z).symm
        closed_interior_local := by
          intro j hj z _ hz hw
          filter_upwards [((E i).domain_open sign (PacketLabel.root m)).mem_nhds (hdom z hz hw)]
            with w h
          rw [Hilbert16.RootTargets.formulaEvaluation_jet_of_index_on ell
            (Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj) Ev [] w]
          exact (Hilbert16.RootTargets.rootValue_eq (E i) h).trans (hjet w).symm
        joinRule := fun j hj => (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
        join_left := fun j hj => (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
        join_right := fun j hj => (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
        interpolation := fun j hj => (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
        rate := fun l => ((A.test i).geometry.determination sign C.firstBand).scale l
        rate_smooth := fun l _ => Hilbert16.RootTargets.root_scale_contDiffOn
          sign C.firstBand_zero l
        rate_piece := by
          intro j hj l z _ _ _
          have heq : j = C.firstBand :=
            Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj
          subst heq
          rfl
        rate_interpolation := fun j hj =>
          (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
        closed_rate_local := by
          intro j hj l z _ _ _
          have heq : j = C.firstBand :=
            Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj
          subst heq
          filter_upwards with w
          rfl
        cover := fun z hz =>
          Hilbert16.RootTargets.root_coupled_cover (A.test i).geometry
            sign C.firstBand_zero hz
        joinConstant := 1
        joinConstant_positive := zero_lt_one
        joinPrecision := 1
        joinPrecision_positive := zero_lt_one
        join_error := fun j hj =>
          (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
        sourceCount := 0
        sourceBand := Fin.elim0
        sourceBand_le := fun q => nomatch q
        source := fun q => nomatch q
        source_in_band := fun q => nomatch q
        source_stops_at_join := fun q => nomatch q
        exact_defect := by
          intro z hz hw
          have hzero := Hilbert16.RootTargets.holomorphic_coordinate_defect
            (Hilbert16.RootTargets.rootValue_analyticAt (E i)
              C.firstBand_zero hz (hdom z hz hw)).differentiableAt
          rw [Finset.univ_eq_empty, Finset.sum_empty]
          exact hzero }
    sourceCount := 0
    sourcePrecision := 1
    sourcePrecision_positive := zero_lt_one
    commonBound := 1
    commonBound_positive := zero_lt_one
    source_count := fun _ _ => le_rfl
    source_precision := fun _ _ q => Fin.elim0 q
    source_prefactor := fun _ _ q => Fin.elim0 q
    source_cost := fun _ _ q => Fin.elim0 q
    join_precision := fun _ _ => le_rfl
    join_constant := fun _ _ => le_rfl }
  let Q : CoupledQuantitativeControl G := {
    far := {
      threshold := B'.threshold
      expressions := B'.threshold_expressions
      packet_ready := fun _ _ h => h }
    raw_labels := by
      intro sign j hj
      have heq : j = C.firstBand :=
        Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj
      subst heq
      rw [Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell]
      exact U.raw_root sign
    retained_joins := by
      intro j hj
      exact (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
    normalizations := by
      intro j hj
      have heq : j = C.firstBand :=
        Hilbert16.RootTargets.eq_of_le_root C.firstBand_zero hj
      subst heq
      refine ⟨[], ?_, ?_⟩
      · intro r hr
        cases hr
      · intro l
        simp only [List.map_nil, List.sum_nil]
        exact (Hilbert16.RootTargets.root_normalization_exponent
          C.firstBand_zero ell l).symm
    zeroth := U.zeroth
    first := U.first
    polylogPower := U.polylogPower
    bufferPower := U.bufferPower
    polylog_bound := U.polylog_bound
    buffer_bound := U.buffer_bound
    sideWeight := U.sideWeight
    side_weight_bound := U.side_weight_bound
    leading_buffer := U.leading_buffer
    epsilon := U.epsilon
    epsilon_positive := U.epsilon_positive
    epsilon_fixed := U.epsilon_fixed
    second_order := U.second_order
    taylor_order := fun hpos => False.elim (Nat.ne_of_gt hpos C.firstBand_zero)
    widthPower := U.widthPower
    room_widths := U.room_widths
    marginConstant := U.marginConstant
    marginConstant_positive := U.marginConstant_positive
    side_margin := U.side_margin
    collar_upper := fun hpos => False.elim (Nat.ne_of_gt hpos C.firstBand_zero)
    collar_window := fun hpos => False.elim (Nat.ne_of_gt hpos C.firstBand_zero)
    domains_open := fun i sign =>
      Hilbert16.RootTargets.isOpen_coupledDomain_root (A.test i).geometry
        sign C.firstBand_zero
    value_overlap := fun _ _ _ => rfl
    rate_overlap := by
      intro i l hl z hz
      exact Hilbert16.RootTargets.root_lateral_scale_eq (E i) C.firstBand_zero hz l
    source_owned := by
      intro i sign q z
      exact Fin.elim0 q
    cutoffLoss := {
      value := fun _ => 0
      nonnegative := fun _ => le_rfl
      tends_zero := tendsto_const_nhds }
    join_cutoff_smooth := by
      intro i sign j hj z
      exact (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
    join_cutoff_loss := by
      intro i sign j hj z
      exact (Hilbert16.RootTargets.not_lt_root C.firstBand_zero hj).elim
    clock_comparison := by
      obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons
        (⟨m - 1, by have h := C.firstBand.isLt; omega⟩ : Fin m)
      exact ⟨t, ht, hte⟩
    gap_comparisons := A.gap_comparisons
    forward_ready := fun hpos => False.elim (Nat.ne_of_gt hpos C.firstBand_zero)
    central_overlap := fun hpos => False.elim (Nat.ne_of_gt hpos C.firstBand_zero)
    inner_proxies := fun hpos => False.elim (Nat.ne_of_gt hpos C.firstBand_zero) }
  exact ⟨G, rfl, rfl, fun _ _ => rfl, Q, rfl⟩

/-- The family-level first-band coupling with coefficients `ell` and its control.
Source: 03-separation.tex:270–294,1211–1224,1335–1354. -/
theorem root_family_coupling_on_bounds {D : PacketData C} {R'' : PacketRequest m n k b}
    {ell : Space m} (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R'')
    (B' : DifferentiatedPacketBounds S₁.family S₁.evaluation)
    (U : Hilbert16.RootTargets.FirstBandUniformData S₁.family S₁.evaluation B')
    (hweight : 2 + ∑ j : Fin m, |ell j| ≤ R''.minimumSideWeight) :
    ∃ G : CoupledFamily S₁.family S₁.evaluation C.firstBand ell,
      G.bounds = B' ∧ G.sourcePrecision = 1 ∧
      ∃ Q : CoupledQuantitativeControl G, Q.far.threshold = B'.threshold := by
  obtain ⟨G, bounds, precision, _, control⟩ :=
    root_family_coupling_on_bounds_with_seam S₁ B' U hweight
  exact ⟨G, bounds, precision, control⟩

/-- The family-level first-band coupling with coefficients `ell` along an exact controlled family
at a refinement of the first-band request without joins.
Source: 03-separation.tex:270–294,1211–1224,1288–1299,1335–1354. -/
theorem exists_uniform_root_coupling_on_bounds_with_seam {D : PacketData C} {R R'' : PacketRequest m n k b}
    {ell : Space m} (hroot : (firstLeafRootRequest F R ell).Refines R'')
    (hjoins : R''.retainedJoins = ∅) (S₁ : ControlledHistoryFamily D R'') (exact : S₁.Exact) :
    ∃ P : UniformCoupling S₁ C.firstBand ell, P.coupled.sourcePrecision = 1 ∧
      (∀ i sign, (P.coupled.packet i sign).joinPrecision = 1) ∧
      P.coupled.bounds.threshold = S₁.bounds.threshold ∧ P.control.far.threshold = S₁.bounds.threshold := by
  rcases hroot with ⟨hlabels, _, hderivs, _, hweight, _, _, _, hjet, _, _, _, _⟩
  have hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R''.labels :=
    fun sign => hlabels (Finset.mem_union_right _ (Hilbert16.RootTargets.rootLabels_mem m sign))
  have hzeroth : [] ∈ R''.derivatives :=
    hderivs (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_zeroth (n + k)))
  have hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R''.derivatives :=
    fun slot => hderivs
      (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_first (n + k) slot))
  have hleading : Hilbert16.RootTargets.leadingSideWeight F ≤ R''.minimumSideWeight := by
    exact (le_max_left _ _).trans (le_max_right _ _) |>.trans hweight
  have hell : 2 + ∑ j : Fin m, |ell j| ≤ R''.minimumSideWeight := by
    exact (le_max_right _ _).trans (le_max_right _ _) |>.trans hweight
  have hjetorder : 2 ≤ R''.jetOrder := (le_max_right _ _).trans hjet
  obtain ⟨U⟩ := family_first_band_uniform_on_bounds S₁ hlabel hzeroth hfirst hleading hjetorder
  obtain ⟨G, bounds, precision, seam, Q, control⟩ :=
    root_family_coupling_on_bounds_with_seam (D := D) (ell := ell) S₁ S₁.bounds U hell
  obtain ⟨P, coupled, far⟩ := exists_uniform_coupling_of_exact_far S₁ exact G Q (by
    intro j hj
    rw [hjoins] at hj
    simp at hj)
  exact ⟨P, by rw [coupled, precision], fun i sign => by rw [coupled, seam], by rw [coupled, bounds], far.trans control⟩

/-- The family-level first-band coupling with coefficients `ell` along an exact controlled family
at a refinement of the first-band request without joins.
Source: 03-separation.tex:270–294,1211–1224,1288–1299,1335–1354. -/
theorem exists_uniform_root_coupling_on_bounds {D : PacketData C} {R R'' : PacketRequest m n k b}
    {ell : Space m} (hroot : (firstLeafRootRequest F R ell).Refines R'')
    (hjoins : R''.retainedJoins = ∅) (S₁ : ControlledHistoryFamily D R'') (exact : S₁.Exact) :
    ∃ P : UniformCoupling S₁ C.firstBand ell, P.coupled.sourcePrecision = 1 ∧
      P.coupled.bounds.threshold = S₁.bounds.threshold ∧ P.control.far.threshold = S₁.bounds.threshold := by
  obtain ⟨P, source, _, bounds, far⟩ :=
    exists_uniform_root_coupling_on_bounds_with_seam hroot hjoins S₁ exact
  exact ⟨P, source, bounds, far⟩

#print axioms exists_uniform_root_coupling_on_bounds

end Hilbert16.CleanRoom
