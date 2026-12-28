import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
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
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootEvaluation
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootGeometry
import Hilbert16.RootTargets.RootOverlap
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootUniform
/-!
# The first-band prefix of a first-leaf chain

On a selected history without retained joins, a later request on the same path
carries the first-band coupling of the first paired leaf.
Source: 03-separation.tex:1211–1224,1288–1299,1335–1354.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/- The first prefix is built on an enlarged finite request on the same path. -/
theorem exists_first_leaf_root (V : PacketPathSupply C D) (ν : Retest.FlagExponent m)
    (h : V.History) (no_joins : (V.state h).request.retainedJoins = ∅) :
    ∃ G₀ : SelectedCoupledPrefix V C.firstBand (exponentCoordinates m ν),
      LaterRequestExtension (V.state h).request G₀.request ∧
      SamePacketPath ((V.state h).family.test ()) G₀.test ∧
      ((V.state h).family.test ()).workingAnchor ≤ G₀.test.workingAnchor ∧
      (G₀.evaluation ()).lift = ((V.state h).evaluation ()).lift := by
  let R := (V.state h).request
  let ell : Space m := exponentCoordinates m ν
  let weight : ℝ := 2 + ∑ j : Fin m, |ell j|
  let R' : PacketRequest m n k b :=
    { R with
      labels := R.labels ∪ Hilbert16.RootTargets.rootLabels m
      derivatives := R.derivatives ∪ Hilbert16.RootTargets.rootDerivativeWords (n + k)
      derivatives_sublist := R.derivatives_sublist.union
        (Hilbert16.RootTargets.rootDerivativeWords_sublistClosed (n + k))
      minimumSideWeight := max R.minimumSideWeight
        (max (Hilbert16.RootTargets.leadingSideWeight F) weight)
      minimumSideWeight_positive :=
        lt_of_lt_of_le R.minimumSideWeight_positive (le_max_left _ _)
      jetOrder := max R.jetOrder 2 }
  have hlater : LaterRequestExtension R R' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ht _ => ht⟩
    · refine ⟨fun _ hx => Finset.mem_union_left _ hx, fun _ hx => hx,
        fun _ hx => Finset.mem_union_left _ hx,
        fun _ hx => hx, le_max_left _ _, fun _ => le_rfl, fun _ hx => hx,
        fun _ hx => hx, le_max_left _ _, le_rfl, le_rfl, fun _ hx => hx, fun _ hx => hx,
        fun _ hx => hx⟩
    · intro j hj
      exact le_rfl
    · intro p hp
      exact hp
    · exact le_rfl
    · exact le_rfl
    · intro r hr hnew j hj l hlj
      exact False.elim (hnew hr)
  have words : HeldDemandsKept R R' := HeldDemandsKept.of_joinless no_joins
  let h' := V.next h R' hlater words
  have hrequested := V.requested h R' hlater words
  rcases hrequested with ⟨hlabels, _, hderivs, _, hweight, _, _, _, hjet, _, _, _, _⟩
  have hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ (V.state h').request.labels :=
    fun sign => hlabels (Finset.mem_union_right _ (Hilbert16.RootTargets.rootLabels_mem m sign))
  have hzeroth : [] ∈ (V.state h').request.derivatives :=
    hderivs (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_zeroth (n + k)))
  have hfirst : ∀ slot : ComplexDerivativeSlot (n + k),
      [slot] ∈ (V.state h').request.derivatives :=
    fun slot => hderivs
      (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_first (n + k) slot))
  have hrequestLeading : Hilbert16.RootTargets.leadingSideWeight F ≤
      (V.state h').request.minimumSideWeight := by
    exact (le_max_left _ _).trans (le_max_right _ _)
      |>.trans hweight
  have hrequestWeight : weight ≤ (V.state h').request.minimumSideWeight := by
    exact (le_max_right _ _).trans (le_max_right _ _)
      |>.trans hweight
  have hsideweight : Hilbert16.RootTargets.leadingSideWeight F ≤
      (V.state h').request.minimumSideWeight := hrequestLeading
  have hjetorder : 2 ≤ (V.state h').request.jetOrder :=
    (le_max_right _ _).trans hjet
  obtain ⟨B', U⟩ := Hilbert16.RootTargets.unitFamilyRaisedUniform
    (V.state h').family (V.state h').evaluation (V.state h').bounds
    hlabel hzeroth hfirst hsideweight hjetorder
  let A := (V.state h').family
  let E := (V.state h').evaluation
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
        normalization_dominance := hrequestWeight.trans ((A.test i).side_weight_guard)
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
  have hjoins : (V.state h').request.retainedJoins = ∅ := by
    have hext := V.extension_joins h R' hlater words
    rw [hext]
    exact no_joins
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
      exact hlabel sign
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
    zeroth := hzeroth
    first := hfirst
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
  let root_prefix : SelectedCoupledPrefix V C.firstBand ell := {
    history := h'
    coupled := G
    control := Q
    no_later_joins := by
      intro j hj
      rw [hjoins] at hj
      exact (Finset.notMem_empty j hj).elim }
  exact ⟨root_prefix, V.compatible h R' hlater words, V.same_path h R' hlater words,
    V.anchor h R' hlater words, V.lifts h R' hlater words⟩

end Hilbert16.PackageProofs.FirstLeafIsolation
