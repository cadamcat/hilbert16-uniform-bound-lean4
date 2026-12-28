import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyCutFrontier
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyCutRegularity
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
/-!
# Nonempty safe cuts for the original proxy family

Choose the cut after the actual narrowed start, the barrier regularity
start, and forward readiness. Each member chooses one safe column in
its prescribed search interval, before the weight is varied.
Source: 03-separation.tex:799–817,825–848,888–898,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Safe nonempty cuts exist without an assumption on their positions
relative to the original working anchors. -/
theorem probe_forward_safe_cuts (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) :
    ∃ left : ι → ℝ, ∀ i,
      (A.test i).workingAnchor - R.backstep ≤ left i ∧
      (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left i ∧
      (B.narrowing i).geometry.commonStart < left i ∧
      (∀ u, left i ≤ u → growth.far.threshold.Ready (A.test i).path u) ∧
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left i < w.re}) ∧
      (∀ z ∈ closure (B.domain i), z.re = left i →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re) ∧
      BddAbove (leftProxyHeights B i (left i)) ∧
      (leftProxyHeights B i (left i)).Nonempty ∧
      0 ≤ sSup (leftProxyHeights B i (left i)) ∧
      ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left i < w.re}),
        z.re = left i ∨ B.x i z = 0 := by
  classical
  obtain ⟨T, hT⟩ := probe_proxy_cut_regularity B
  have heach (i : ι) : ∃ left : ℝ,
      (A.test i).workingAnchor - R.backstep ≤ left ∧
      (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left ∧
      (B.narrowing i).geometry.commonStart < left ∧
      (∀ u, left ≤ u → growth.far.threshold.Ready (A.test i).path u) ∧
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) ∧
      (∀ z ∈ closure (B.domain i), z.re = left →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re) := by
    obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_ready_coupledFarThreshold growth.far i)
    let a := max ((A.test i).workingAnchor - R.backstep)
      (max ((A.test i).workingAnchor - R.backstep + growth.backstep)
        (max ((B.narrowing i).geometry.commonStart + 1) (max T U)))
    have ha : (A.test i).workingAnchor - R.backstep ≤ a := le_max_left _ _
    have hb : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ a :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hc : (B.narrowing i).geometry.commonStart + 1 ≤ a :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hd : T ≤ a := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have he : U ≤ a := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    obtain ⟨left, hleft, hsafe⟩ := growth.safe_columns i a hb
      (fun u hu => hU u (he.trans hu.1))
    exact ⟨left, ha.trans hleft.1, hb.trans hleft.1, by linarith [hc.trans hleft.1],
      fun u hu => hU u (he.trans (hleft.1.trans hu)),
      hT i left (hd.trans hleft.1), hsafe⟩
  choose left hback hstart hnarrow hready hregular hsafe using heach
  refine ⟨left, fun i => ⟨hback i, hstart i, hnarrow i, hready i,
    hregular i, hsafe i, ?_, ?_, ?_, probe_proxy_cut_frontier B i (left i) (hnarrow i).le⟩⟩
  · refine ⟨B.comparison * (A.test i).path.scale p (left i), ?_⟩
    rintro x ⟨z, hz, hre, rfl⟩
    simpa only [CoupledProxyFamily.x, CoupledProxyFamily.barrier, hre] using B.barrier_bound i z hz
  · have hmem : ((left i : ℝ) : ℂ) ∈ B.domain i :=
      ⟨true, real_mem_coupled_domain (B.narrowing i).geometry true p (left i) (hnarrow i)⟩
    exact ⟨B.x i (left i : ℂ), (left i : ℂ), subset_closure hmem, by simp, rfl⟩
  · have hmem : ((left i : ℝ) : ℂ) ∈ B.domain i :=
      ⟨true, real_mem_coupled_domain (B.narrowing i).geometry true p (left i) (hnarrow i)⟩
    have hbound : BddAbove (leftProxyHeights B i (left i)) := by
      refine ⟨B.comparison * (A.test i).path.scale p (left i), ?_⟩
      rintro x ⟨z, hz, hre, rfl⟩
      simpa only [CoupledProxyFamily.x, CoupledProxyFamily.barrier, hre] using B.barrier_bound i z hz
    exact (B.positive i (left i : ℂ) hmem).le.trans
      (le_csSup hbound ⟨(left i : ℂ), subset_closure hmem, by simp, rfl⟩)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
