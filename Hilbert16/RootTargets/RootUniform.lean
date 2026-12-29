import Hilbert16.RootTargets.RootThreshold
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootWidths
import Hilbert16.Blueprint.Pending.GoodCollarMargin
/-
Uniform data for one empty-join history, and for an empty-join family whose
smallest reference logarithms share one bound on each compact initial interval.

A single test has one polylogarithm, one buffer, one side weight and one
epsilon. The empty-join working request supplies both root labels, the empty
jet, every first-order jet and a second-order angular jet. Once every room
starts before a ready anchor, one reference power bounds the side width and
the collar width, and the frozen good-collar margin at the family common bound
supplies the side margin. The leading buffer follows from the empty-join side weight.
For a whole
family the same data is filled after one threshold is raised past every room
start, using one polylogarithm, one buffer, one side weight and one positive
epsilon.
Source: 03-separation.tex:91–112,174–205,1211–1224.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Raised uniform data for a Unit family over a general request. The root
labels, jets, side-weight bound and jet-order bound are explicit hypotheses;
everything else (threshold raising, width powers, good-collar margin) is
request-independent. This is the form needed on a later `next` state, whose
request is no longer the empty-join working request.
Source: 03-separation.tex:91–112,174–205,1211–1224. -/
def unitFamilyRaisedUniform {Rq : PacketRequest m n k b}
    (A : ControlledPacketTests F b Rq Unit)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ Rq.labels)
    (hzeroth : [] ∈ Rq.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ Rq.derivatives)
    (hsideweight : leadingSideWeight F ≤ Rq.minimumSideWeight)
    (hjetorder : 2 ≤ Rq.jetOrder) :
    Σ' (B' : DifferentiatedPacketBounds A E), FirstBandUniformData A E B' := by
  let hexists := exists_member_room_ready_threshold A () B.threshold
    (fun e he => B.threshold_expressions e he)
  let H := Classical.choose hexists
  have hH : (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ u, H.Ready (A.test ()).path u → B.threshold.Ready (A.test ()).path u) ∧
      (∀ u, (A.test ()).path.start < u → H.Ready (A.test ()).path u →
        ∀ sign j, ((A.test ()).geometry.room sign j).start < u) :=
    Classical.choose_spec hexists
  let hexpr := hH.1
  let hready0 := hH.2.1
  let hroom0 := hH.2.2
  let hready : ∀ i u, H.Ready (A.test i).path u →
      B.threshold.Ready (A.test i).path u :=
    fun i u hu => by
      cases i
      exact hready0 u hu
  let B' := differentiatedPacketBounds_of_stronger B H hready hexpr
  have hthreshold : B'.threshold = H := rfl
  have hfixed : ∀ i (j : Fin m), (A.test i).geometry.epsilon j =
      ((A.test ()).geometry.epsilon j) := by
    intro i j
    cases i
    rfl
  let hmargin' : ∀ i sign j u, (A.test i).path.start < u →
      B'.threshold.Ready (A.test i).path u →
      (A.test i).geometry.epsilon j /
          (A.commonBound * (A.test i).path.rate j u ^ 2) ≤
        ((A.test i).geometry.room sign j).collarWidth u := by
    intro i sign j u hstart hR
    cases i
    rw [hthreshold] at hR
    exact controlled_good_collar_margin A (A.test ()).geometry.epsilon hfixed
      () sign j u (hroom0 u hstart hR sign j)
  let hroom : ∀ i u, (A.test i).path.start < u →
      B'.threshold.Ready (A.test i).path u →
      ∀ sign j, ((A.test i).geometry.room sign j).start < u :=
    fun i u hstart hR => by
      cases i
      rw [hthreshold] at hR
      exact hroom0 u hstart hR
  let G := (A.test ()).geometry
  have hsidePower :=
    exists_side_width_power (F := F) (Bpow := G.bufferPower) (C := G.constant)
  let Ws := Classical.choose hsidePower
  have hWs : ∀ {P : FreePath F} (G' : AngularGeometry P),
      G'.constant ≤ G.constant → G'.bufferPower ≤ G.bufferPower →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G'.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Ws * P.rate j u) ≤
          (G'.room sign j).sideWidth u :=
    Classical.choose_spec hsidePower
  have hcollarPower := exists_collar_width_power G
  let Wc := Classical.choose hcollarPower
  have hWc : ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
      1 / ((1 + (A.test ()).path.referenceLog j u) ^ Wc *
          (A.test ()).path.rate j u) ≤ (G.room sign j).collarWidth u :=
    Classical.choose_spec hcollarPower
  exact ⟨B', {
    raw_root := hlabel
    zeroth := hzeroth
    first := hfirst
    polylogPower := G.polylogPower
    polylog_bound := by
      intro i
      cases i
      exact le_rfl
    bufferPower := G.bufferPower
    buffer_bound := by
      intro i
      cases i
      exact le_rfl
    sideWeight := G.sideWeight
    side_weight_bound := by
      intro i
      cases i
      exact le_rfl
    leading_buffer := fun i r child hfree hlt hpos hzero => by
      cases i
      exact leading_buffer_of_sideWeight F (A.test ()).geometry
        (hsideweight.trans (A.test ()).side_weight_guard)
        r child hfree hlt hpos hzero
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    epsilon_fixed := by
      intro i
      cases i
      intro _j
      rfl
    second_order := by
      intro i
      cases i
      have horder := (A.test ()).geometry_order
      exact le_trans (le_trans hjetorder (Nat.le_add_right _ _)) horder
    widthPower := max Ws Wc
    room_widths := by
      intro i sign j u hstart hreadyU
      cases i
      replace hstart := (A.test ()).geometry.path_start.trans_lt hstart
      rw [hthreshold] at hreadyU
      have hstartRoom := hroom0 u hstart hreadyU sign j
      have hside := hWs G (le_refl _) (le_refl _) sign j u hstartRoom
      have hcollar := hWc sign j u hstartRoom
      have href : 1 < (A.test ()).path.referenceLog j u :=
        G.reference_positive sign j j u hstartRoom
      have hbase : (1 : ℝ) ≤ 1 + (A.test ()).path.referenceLog j u := by linarith
      have hrate : 0 < (A.test ()).path.rate j u := G.rates_positive sign j u hstartRoom
      exact ⟨one_div_reference_antitone (P := (A.test ()).path) hbase hrate
          (le_max_left _ _) hside,
        one_div_reference_antitone (P := (A.test ()).path) hbase hrate
          (le_max_right _ _) hcollar⟩
    marginConstant := A.commonBound
    marginConstant_positive := A.commonBound_positive
    side_margin := fun i sign j u hu => hmargin' i sign j u ((A.test i).geometry.path_start.trans_lt hu)
  }⟩

end Hilbert16.RootTargets
