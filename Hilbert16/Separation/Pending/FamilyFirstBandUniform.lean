import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GoodCollarMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootThreshold
import Hilbert16.RootTargets.RootWidths
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# Raised first-band uniform data along a controlled family

Along a controlled family of selected histories at a request with the root labels, the empty and
first-order words, the leading side weight and jet order two, one threshold over the family's own
expressions raises the family bounds so that the first-band uniform data hold for every member.
Source: 03-separation.tex:91–112,174–205,1211–1224,1335–1354.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One raised threshold gives the first-band uniform data along a controlled family that lists
the anchor clock and whose working anchors lie within one offset after its path anchors: the clock
puts the raised threshold past every member's working anchor, where its geometries may begin.
Source: 03-separation.tex:91–112,174–205,1211–1224,1335–1354. -/
theorem exists_family_first_band_uniform {D : PacketData C} {R'' : PacketRequest m n k b}
    (S₁ : ControlledHistoryFamily D R'')
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R''.labels)
    (hzeroth : [] ∈ R''.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R''.derivatives)
    (hsideweight : Hilbert16.RootTargets.leadingSideWeight F ≤ R''.minimumSideWeight)
    (hjetorder : 2 ≤ R''.jetOrder)
    (hclock : ∃ t ∈ S₁.family.threshold.comparisons,
      t.1 = RateExpression.sinceAnchor)
    (hoffset : ∃ M : ℝ, ∀ q,
      (S₁.family.test q).workingAnchor ≤ (S₁.family.test q).path.anchor + M) :
    ∃ B' : DifferentiatedPacketBounds S₁.family S₁.evaluation,
      Nonempty (Hilbert16.RootTargets.FirstBandUniformData S₁.family S₁.evaluation B') := by
  classical
  -- The anchor clock and the anchor offset: readiness of the clock past `Moff` is past every
  -- working anchor (the geometries may begin at the working-anchor floor).
  obtain ⟨Moff, hMoff⟩ := hoffset
  obtain ⟨tc, htc, htc_eq⟩ := hclock
  -- The raised threshold: everything the family half supplies, with every comparison
  -- pushed past the clock level `exp (start + 1)` of the uniform geometry.
  let level : ℝ := max (Real.exp (S₁.geometry.start + 1)) Moff
  let H : RateThreshold m :=
    raiseComparisonThreshold S₁.bounds.threshold S₁.family.threshold level
  have hexpr : ∀ e ∈ H.comparisons,
      ∃ t ∈ S₁.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact S₁.bounds.threshold_expressions e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  have hready : ∀ i u, H.Ready (S₁.family.test i).path u →
      S₁.bounds.threshold.Ready (S₁.family.test i).path u :=
    fun _ _ hu => raiseComparisonThreshold_ready_base hu
  have hroom : ∀ i u, (S₁.family.test i).geometry.commonStart < u →
      H.Ready (S₁.family.test i).path u →
      ∀ sign j, ((S₁.family.test i).geometry.room sign j).start < u := by
    intro i u hstart _ sign j
    rwa [(S₁.family.test i).geometry.common_start]
  let B' : DifferentiatedPacketBounds S₁.family S₁.evaluation :=
    Hilbert16.RootTargets.differentiatedPacketBounds_of_stronger
      S₁.bounds H hready hexpr
  have hthreshold : B'.threshold = H := rfl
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
  refine ⟨B', ⟨{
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
      intro i sign j u hstart hreadyU
      rw [hthreshold] at hreadyU
      have hstartRoom := hroom i u hstart hreadyU sign j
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
      intro i sign j u hstart hreadyU
      rw [hthreshold] at hreadyU
      exact controlled_good_collar_margin S₁.family S₁.geometry.epsilon
        S₁.geometry.epsilon_fixed i sign j u (hroom i u hstart hreadyU sign j)
  }⟩⟩

end Hilbert16.Separation
