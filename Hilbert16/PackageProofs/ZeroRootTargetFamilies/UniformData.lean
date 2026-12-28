import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GoodCollarMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootUniform
import Hilbert16.RootTargets.RootWidths
/-!
# Common first-band controls on the original family

Source: 02-flags.tex:288–350; 03-separation.tex:91–112,174–205,1335–1374.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

open Hilbert16.RootTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {R : PacketRequest m n k b}

/-- The admitted first-band room sits in the raw root domain once that label is requested.
Source: 03-separation.tex:91–112. -/
theorem root_room_in_raw {T : PacketTest F n b R} (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0)
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels) (sign : Bool) :
    T.admittedRegion E.coverageThreshold sign p .band ⊆ E.domain sign (PacketLabel.root m) := by
  have hroot : (⟨p.castSucc, prefixCoefficients (0 : Space m) p⟩ : PacketLabel m) =
      PacketLabel.root m := zero_band_raw_label hp (0 : Space m)
  rw [← hroot]
  exact E.requested_band sign p (prefixCoefficients (0 : Space m) p) (by
    rw [hroot]
    exact hlabel sign)

/-- The uniform width and collar estimates use the original threshold.
The common start is the left endpoint of every room in the test.
Source: 03-separation.tex:91–112,174–205,1335–1392 and 04-calculus.tex:36–57. -/
def raiseUniform {Rq : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b Rq ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (polylogPower : ℕ)
    (hpolylog : ∀ i, (A.test i).geometry.polylogPower ≤ polylogPower)
    (bufferPower : ℕ)
    (hbuffer : ∀ i, (A.test i).geometry.bufferPower ≤ bufferPower)
    (sideWeight : ℝ)
    (hside : ∀ i, (A.test i).geometry.sideWeight ≤ sideWeight)
    (epsilon : Fin m → ℝ)
    (hepsilon_pos : ∀ j, 0 < epsilon j)
    (hepsilon : ∀ i j, (A.test i).geometry.epsilon j = epsilon j)
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ Rq.labels)
    (hzeroth : [] ∈ Rq.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ Rq.derivatives)
    (hsideweight : leadingSideWeight F ≤ Rq.minimumSideWeight)
    (hjetorder : 2 ≤ Rq.jetOrder) :
    Σ' (B' : DifferentiatedPacketBounds A E), FirstBandUniformData A E B' := by
  classical
  let ε0 := (Finset.univ : Finset (Fin m)).inf'
    ⟨C.firstBand, Finset.mem_univ _⟩ epsilon
  have hεpos : 0 < ε0 :=
    (Finset.lt_inf'_iff _).mpr fun j _hj => hepsilon_pos j
  have hsidePower := exists_side_width_power (F := F)
    (Bpow := bufferPower) (C := A.commonBound)
  let Ws := Classical.choose hsidePower
  have hWs : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ A.commonBound → G.bufferPower ≤ bufferPower →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Ws * P.rate j u) ≤
          (G.room sign j).sideWidth u :=
    Classical.choose_spec hsidePower
  have hcollarPower := exists_collar_width_power_uniform (F := F)
    (C := A.commonBound) (ε0 := ε0) (Ppow := polylogPower)
    A.commonBound_positive hεpos
  let Wc := Classical.choose hcollarPower
  have hWc : ∀ {P : FreePath F} (G : AngularGeometry P),
      G.constant ≤ A.commonBound → G.polylogPower ≤ polylogPower →
      (∀ j, ε0 ≤ G.epsilon j) →
      ∀ (sign : Bool) (j : Fin m) (u : ℝ), (G.room sign j).start < u →
        1 / ((1 + P.referenceLog j u) ^ Wc * P.rate j u) ≤
          (G.room sign j).collarWidth u :=
    Classical.choose_spec hcollarPower
  exact ⟨B, {
    raw_root := hlabel
    zeroth := hzeroth
    first := hfirst
    polylogPower := polylogPower
    polylog_bound := hpolylog
    bufferPower := bufferPower
    buffer_bound := hbuffer
    sideWeight := sideWeight
    side_weight_bound := hside
    leading_buffer := fun i r child hfree hlt hpos hzero =>
      leading_buffer_of_sideWeight F (A.test i).geometry
        (hsideweight.trans (A.test i).side_weight_guard)
        r child hfree hlt hpos hzero
    epsilon := epsilon
    epsilon_positive := hepsilon_pos
    epsilon_fixed := hepsilon
    second_order := by
      intro i
      have horder := (A.test i).geometry_order
      exact le_trans (le_trans hjetorder (Nat.le_add_right _ _)) horder
    widthPower := max Ws Wc
    room_widths := by
      intro i sign j u hstart _
      have hstartRoom : ((A.test i).geometry.room sign j).start < u := by
        rwa [(A.test i).geometry.common_start]
      have hside := hWs (A.test i).geometry (A.geometry_bound i) (hbuffer i)
        sign j u hstartRoom
      have hεle : ∀ j', ε0 ≤ (A.test i).geometry.epsilon j' := by
        intro j'
        rw [hepsilon i j']
        exact Finset.inf'_le epsilon (Finset.mem_univ j')
      have hcollar := hWc (A.test i).geometry (A.geometry_bound i) (hpolylog i)
        hεle sign j u hstartRoom
      have href : 1 < (A.test i).path.referenceLog j u :=
        (A.test i).geometry.reference_positive sign j j u hstartRoom
      have hbase : (1 : ℝ) ≤ 1 + (A.test i).path.referenceLog j u := by linarith
      have hrate : 0 < (A.test i).path.rate j u :=
        (A.test i).geometry.rates_positive sign j u hstartRoom
      exact ⟨one_div_reference_antitone (P := (A.test i).path) hbase hrate
          (le_max_left _ _) hside,
        one_div_reference_antitone (P := (A.test i).path) hbase hrate
          (le_max_right _ _) hcollar⟩
    marginConstant := A.commonBound
    marginConstant_positive := A.commonBound_positive
    side_margin := fun i sign j u hu _ =>
      controlled_good_collar_margin A epsilon hepsilon i sign j u
        (by rwa [(A.test i).geometry.common_start])
  }⟩


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
