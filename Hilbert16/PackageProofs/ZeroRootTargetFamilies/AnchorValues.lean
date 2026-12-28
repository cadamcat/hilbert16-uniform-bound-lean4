import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalAnchors
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
/-!
# The actual central values at the original anchors

Source: 03-separation.tex:114–120,222–227.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RootTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The raw root lift is the first-band lift. -/
theorem root_raw_lift_eq_band (E : PacketEvaluation C T) (sign : Bool) :
    (E.raw sign (PacketLabel.root m)).lift = E.lift sign C.firstBand := by
  have hlabel : (⟨C.firstBand.castSucc,
      prefixCoefficients (0 : Space m) C.firstBand⟩ : PacketLabel m) =
      PacketLabel.root m :=
    zero_band_raw_label C.firstBand_zero (0 : Space m)
  rw [← hlabel]
  exact E.raw_lift sign C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)

/-- A raw root jet equals the central representative of its lift. -/
theorem root_jet_eq_central (E : PacketEvaluation C T) (sign : Bool) {z : ℂ}
    (hz : z ∈ E.domain sign (PacketLabel.root m))
    (s : RepresentativeAt C.central ((E.raw sign (PacketLabel.root m)).lift) (T.input z)) :
    (E.raw sign (PacketLabel.root m)).jet [] z = s.value := by
  obtain ⟨W, r, _, hzW, hr, hjet⟩ :=
    (E.raw sign (PacketLabel.root m)).locally_represented z hz
  obtain ⟨hx, hv⟩ := hjet z ⟨hzW, hz⟩
  obtain ⟨s0⟩ := C.root_coverage sign r (T.input z) hx
  have htag : C.central.tag s0.representative = C.central.tag s.representative :=
    s0.same_lift.trans (hr.trans s.same_lift.symm)
  calc
    (E.raw sign (PacketLabel.root m)).jet [] z
        = (C.raw sign (PacketLabel.root m)).value r (T.input z) := hv []
    _ = s0.value := C.root_identity sign _ _ ⟨r, hx, rfl⟩ s0
    _ = s.value := C.central.overlap _ _ htag ⟨s0.contains, s.contains⟩

/-- At the anchor input and lift, the raw root jet is the stored central value. -/
theorem root_anchor_jet_eq_central (targets : PacketTargets C R)
    (E : PacketEvaluation C T) (q : ℕ)
    (hinput : T.input T.workingAnchor = fun j => (targets.point q j : ℂ))
    (hlift : E.lift true C.firstBand = targets.lift q)
    (hdom : ((T.workingAnchor : ℝ) : ℂ) ∈ E.domain true (PacketLabel.root m)) :
    (E.raw true (PacketLabel.root m)).jet [] (T.workingAnchor : ℂ) =
      (targets.central q).value := by
  have hraw : (E.raw true (PacketLabel.root m)).lift = targets.lift q :=
    (root_raw_lift_eq_band E true).trans hlift
  suffices
      ∀ (lift : Tag) (x : ComplexSpace (n + k))
        (hlift' : lift = (E.raw true (PacketLabel.root m)).lift)
        (hpoint : x = T.input (T.workingAnchor : ℂ))
        (s : RepresentativeAt C.central lift x),
        (E.raw true (PacketLabel.root m)).jet [] (T.workingAnchor : ℂ) = s.value by
    exact this (targets.lift q) (fun j => (targets.point q j : ℂ)) hraw.symm hinput.symm
      (targets.central q)
  intro lift x hlift' hpoint s
  subst hlift'
  subst hpoint
  exact root_jet_eq_central E true hdom s

/-- At the anchor input and lift, the raw root jet is the target value. -/
theorem root_anchor_jet_eq_actual (targets : PacketTargets C R)
    (E : PacketEvaluation C T) (q : ℕ)
    (hinput : T.input T.workingAnchor = fun j => (targets.point q j : ℂ))
    (hlift : E.lift true C.firstBand = targets.lift q)
    (hdom : ((T.workingAnchor : ℝ) : ℂ) ∈ E.domain true (PacketLabel.root m)) :
    (E.raw true (PacketLabel.root m)).jet [] (T.workingAnchor : ℂ) =
      targets.actualValue q := by
  rw [PacketTargets.actualValue]
  exact root_anchor_jet_eq_central targets E q hinput hlift hdom

/-- On the narrowed first-band domain, the proxy value is the target value.
The packet value is the raw root jet, and that jet is the stored central value. -/
theorem root_proxy_anchor_eq_actual
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} (hp : p.val = 0)
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (B : DifferentiatedPacketBounds A E)
    (proxy : CoupledProxyFamily (rootCoupledFamily A E hp hlabel B))
    (targets : PacketTargets C R) (i : ι) (q : ℕ)
    (hinput : (A.test i).input (A.test i).workingAnchor =
      fun j => (targets.point q j : ℂ))
    (hlift : (E i).lift true C.firstBand = targets.lift q)
    (hdom : (((A.test i).workingAnchor : ℝ) : ℂ) ∈
      (E i).domain true (PacketLabel.root m))
    (hmem : (((A.test i).workingAnchor : ℝ) : ℂ) ∈
      coupledDomain (proxy.narrowing i).geometry true p) :
    targets.actualValue q =
      proxy.value i (((A.test i).workingAnchor : ℝ) : ℂ) := by
  have hjet := root_anchor_jet_eq_actual targets (E i) q hinput hlift hdom
  have hpacket :
      ((rootCoupledFamily A E hp hlabel B).packet i true).value
          (((A.test i).workingAnchor : ℝ) : ℂ) =
        ((E i).raw true (PacketLabel.root m)).jet []
          (((A.test i).workingAnchor : ℝ) : ℂ) := rootValue_eq (E i) hdom
  rw [← hjet, ← hpacket]
  exact (proxy.value_on i true hmem).symm

namespace OriginalRootAnchors

variable {D : PacketData C}
  {targets : PacketTargets C (D.plan (rootRequest D)).working}

/-- The original evaluations retain the target lift at both signs. -/
theorem anchor_lift (S : OriginalRootAnchors D targets) (q : ℕ) (sign : Bool) :
    (S.tests.evaluation q).lift sign C.firstBand =
      targets.lift (S.tests.subsequence q) := by
  have hfb : targets.firstBand = C.firstBand :=
    Fin.ext (targets.firstBand_zero.trans C.firstBand_zero.symm)
  have h := S.tests.anchor_lift q sign
  rwa [hfb] at h

/-- A real anchor at which the bounds are ready is in each original first-band raw domain:
it lies below the side of the first band and in the working window.
Source: 03-separation.tex:91–147,1335–1354 and 04-calculus.tex:46–77. -/
theorem anchor_raw_domain (S : OriginalRootAnchors D targets) (q : ℕ) (sign : Bool)
    (hready : S.bounds.threshold.Ready (S.tests.family.test q).path
      (S.tests.family.test q).workingAnchor) :
    (((S.tests.family.test q).workingAnchor : ℝ) : ℂ) ∈
      (S.tests.evaluation q).domain sign (PacketLabel.root m) := by
  have hfb : targets.firstBand = C.firstBand :=
    Fin.ext (targets.firstBand_zero.trans C.firstBand_zero.symm)
  have h := S.tests.anchor_room q sign
  rw [hfb] at h
  have hstart : ((S.tests.family.test q).geometry.room sign C.firstBand).start <
      (S.tests.family.test q).workingAnchor := h.1
  have hord := ((S.tests.family.test q).geometry.room sign C.firstBand).ordered _ hstart
  have hsmall := ((S.tests.family.test q).geometry.room sign C.firstBand).collar_small _ hstart
  have hside := ((S.tests.family.test q).geometry.room sign C.firstBand).side_positive _ hstart
  have hcol := ((S.tests.family.test q).geometry.room sign C.firstBand).collar_positive _ hstart
  have hbelow : (((S.tests.family.test q).workingAnchor : ℝ) : ℂ) ∈
      ((S.tests.family.test q).geometry.room sign C.firstBand).belowSide := by
    refine ⟨h, ?_⟩
    simp only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]
    linarith [hord.2.1, hsmall.1, hcol, hside]
  exact root_cover_of_bounds S.bounds C.firstBand_zero (emptyJoinRoot_working_label D) q sign _
    ⟨hbelow, sub_le_self _ (D.plan (rootRequest D)).working.backstep_nonnegative, hready⟩

/-- The coupled packet reads the original central value at a ready real anchor. -/
theorem packet_actualValue (S : OriginalRootAnchors D targets) (q : ℕ)
    (hready : S.bounds.threshold.Ready (S.tests.family.test q).path
      (S.tests.family.test q).workingAnchor) :
    (S.coupled.packet q true).value (S.tests.family.test q).workingAnchor =
      targets.actualValue (S.tests.subsequence q) := by
  exact (rootValue_eq (S.tests.evaluation q) (S.anchor_raw_domain q true hready)).trans
    (root_anchor_jet_eq_actual targets (S.tests.evaluation q)
      (S.tests.subsequence q) (S.tests.anchor_input q) (S.anchor_lift q true)
      (S.anchor_raw_domain q true hready))

/-- Any chosen proxy agrees with that same target on its narrowed anchor domain. -/
theorem proxy_actualValue (S : OriginalRootAnchors D targets)
    (proxy : CoupledProxyFamily S.coupled) (q : ℕ)
    (hmem : (((S.tests.family.test q).workingAnchor : ℝ) : ℂ) ∈
      coupledDomain (proxy.narrowing q).geometry true C.firstBand) :
    targets.actualValue (S.tests.subsequence q) =
      proxy.value q (S.tests.family.test q).workingAnchor := by
  have hready : S.bounds.threshold.Ready (S.tests.family.test q).path
      (S.tests.family.test q).workingAnchor :=
    proxy.far.packet_ready q _ (proxy.ready q _ ⟨true, hmem⟩)
  rw [← S.packet_actualValue q hready]
  exact (proxy.value_on q true hmem).symm

end OriginalRootAnchors

end Hilbert16.PackageProofs.ZeroRootTargetFamilies
