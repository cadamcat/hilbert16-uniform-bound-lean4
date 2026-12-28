import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.FinalGraphs
import Hilbert16.Separation.FinalSideInstantiation
import Hilbert16.Separation.InwardBandPositivity
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
The common final correction family admits actual angular narrowings on
its original cuts. The same continuous zero sides and analytic closure
estimates are retained for subsequent holomorphic proxy construction.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The same final corrected family has complete angular narrowings,
with a single common raw-error modulus. All zero graphs, polynomial
margins, eligible real windows and analytic graph closures are retained. -/
theorem exists_final_coupled_side_narrowings (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hlast : p.val + 1 = m) :
    ∃ (far : CoupledFarThreshold G) (error rawError : VanishingModulus)
      (bias : ℂ → ℂ) (D cutFloor : ℝ), 0 < D ∧ 0 ≤ cutFloor ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      (∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.error.value u < 1 ∧ 18 ≤ (A.test i).path.referenceLog p u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ (cut start : ℝ) (side : Bool → ℝ → ℝ),
        0 ≤ cut ∧ cutFloor ≤ cut ∧ (A.test i).geometry.commonStart < start ∧ cut < start ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep ∧
          start < (A.test i).workingAnchor - R.backstep + 1) ∧
        (∀ sign, Continuous (side sign)) ∧
        (∀ sign u, start ≤ u →
          side sign u ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u) ∧
          (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u (side sign u))).re = 0 ∧
          (∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ↔ v = side sign u) ∧
          (∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re ↔ v < side sign u)) ∧
        (∀ sign u, start ≤ u →
          (A.test i).geometry.epsilon p /
              (8 * Real.exp 2 * ((A.test i).path.rate p u) ^ 2) ≤
            side sign u - ((A.test i).geometry.room sign p).good u) ∧
        (∃ N : AngularNarrowing (A.test i).geometry p,
          N.geometry.commonStart = start ∧
          (∀ sign j, (N.geometry.room sign j).domain =
            (rootClippedRoom (A.test i).geometry sign j).domain ∩ {z : ℂ | start < z.re}) ∧
          (∀ sign, (N.geometry.room sign p).side = side sign) ∧
          (∀ sign, N.geometry.sideDefining sign p = fun z =>
            scalePowerBarrier (Complex.exp (Complex.exp z) - bias z)
              (subtractiveLogLift (Complex.exp z) (bias z)) (A.test i).geometry.sidePower) ∧
          N.geometry.sideWeight = (A.test i).geometry.sideWeight ∧
          N.geometry.sidePower = (A.test i).geometry.sidePower ∧
          (∀ u, N.geometry.error.value u = (A.test i).geometry.error.value u + rawError.value u)) ∧
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | cut < z.re}
        let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
        IsOpen V ∧
        (∀ u : ℝ, start < u → (u : ℂ) ∈ V) ∧
        (∀ a : ℝ, (A.test i).geometry.commonStart ≤ a →
          (∀ v, a - 1 ≤ v → far.threshold.Ready (A.test i).path v) →
          ∀ u : ℝ, a + 1 ≤ u → (u : ℂ) ∈ V) ∧
        (∀ z ∈ V, 0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower z).re) ∧
        (∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
          0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        closure V ⊆ U ∧
        (∀ z ∈ closure V, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r →
          AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i cut bias r) (closure V)) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i cut bias r) (closure V)) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          Complex.exp (inwardBiasedCoupledLogarithm G i cut bias r z) =
            inwardBiasedCoupledRate G i cut bias r z) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          ‖inwardBiasedCoupledRate G i cut bias r z - fullCoupledRate G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ closure V →
          ‖inwardBiasedCoupledLogarithm G i cut bias r z - fullRawLog G i r z‖ ≤ error.value z.re) ∧
        (∀ z ∈ closure V, 16 ≤ (inwardBiasedCoupledLogarithm G i cut bias p z).re) ∧
        (∀ z ∈ closure V,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i cut bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) := by
  obtain ⟨far, error, bias, D, cutFloor, hD, hfloor, hbiasAnalytic, hbiasLimit,
      hbiasSmall, hnumeric, hQ, hfamily⟩ :=
    exists_final_coupled_positive_domains_with_margin G Q hlast
  obtain ⟨rawError, hraw⟩ := exists_final_terminal_raw_error G Q hlast hbiasLimit hbiasSmall
  refine ⟨far, error, rawError, bias, D, cutFloor, hD, hfloor, hbiasAnalytic, hbiasLimit,
    hbiasSmall, hnumeric, hQ, ?_⟩
  intro i
  obtain ⟨cut, start, side, hcut, hcutFloor, hstart, hcutStart, hready, hforward,
      hcontinuous, hside, hgap, hgraph⟩ := hfamily i
  refine ⟨cut, start, side, hcut, hcutFloor, hstart, hcutStart, hready, hforward,
    hcontinuous, hside, hgap, ?_, hgraph⟩
  refine exists_final_side_narrowing Q hlast i cut start bias rawError hstart side hcontinuous
    (fun sign u hu => (hside sign u hu).1)
    (fun sign u hu => (hside sign u hu.le).2.1)
    (fun sign u hu => hgap sign u hu.le) ?_ hgraph.2.2.2.1
  intro sign z hlate hz
  have hpath : (A.test i).path.start < z.re :=
    (A.test i).geometry.path_start.trans_lt (hstart.trans hlate)
  have hcutLate : cut ≤ z.re := (hcutStart.trans hlate).le
  have hnum := hnumeric i z.re (hstart.trans hlate) (hready z.re hcutLate)
  exact hraw i sign cut (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z
    (hcutFloor.trans hcutLate) hz hnum.1.le hnum.2
    (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_final_coupled_side_narrowings
