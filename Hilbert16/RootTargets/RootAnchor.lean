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
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootOverlap
import Hilbert16.RootTargets.RootPacket
/-
The raw root jet at a real anchor is the target's central value.

The jet equals a raw representative, that representative equals the central
representative of the same lift, and the target stores this central
representative at the anchor input.
Source: 03-separation.tex:114–120,222–227.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R}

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

#print axioms root_raw_lift_eq_band
#print axioms root_jet_eq_central
#print axioms root_anchor_jet_eq_central
#print axioms root_anchor_jet_eq_actual
#print axioms root_proxy_anchor_eq_actual

end Hilbert16.RootTargets
