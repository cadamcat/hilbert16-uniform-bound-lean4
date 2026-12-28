import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootGeometry
import Hilbert16.RootTargets.RootPacket
import Hilbert16.Separation.RootLogarithms
/-
The two lateral first-band packets have the same value and the same rates.

Both values are raw root jets. Those jets share one central representative,
and the two root lifts agree, so the values agree on the overlap of the
coupled domains. The rates are the first-band determination scales, and
those scales agree because the two root backgrounds agree.
Source: 03-separation.tex:114–120,270–294; 04-calculus.tex:90–100.
-/
namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R}

/-- The first-band index is the core's first band. -/
theorem eq_firstBand_of_val_zero {p : Fin m} (hp : p.val = 0) : p = C.firstBand := by
  apply Fin.ext
  rw [hp, C.firstBand_zero]

/-- Lateral raw root jets with the common root lift have the same value. -/
theorem root_lateral_jet_eq (E : PacketEvaluation C T) {p : Fin m} (hp : p.val = 0)
    (hraw : ∀ sign,
      (T.geometry.room sign p).domain ⊆ E.domain sign (PacketLabel.root m))
    {z : ℂ}
    (hz : z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) :
    (E.raw true (PacketLabel.root m)).jet [] z =
      (E.raw false (PacketLabel.root m)).jet [] z := by
  have hband : p = C.firstBand := eq_firstBand_of_val_zero (C := C) hp
  have hlabel : (⟨C.firstBand.castSucc,
      prefixCoefficients (0 : Space m) C.firstBand⟩ : PacketLabel m) =
      PacketLabel.root m := by
    rw [← hband]
    exact zero_band_raw_label hp (0 : Space m)
  have hleft : (E.raw true (PacketLabel.root m)).lift = E.lift true C.firstBand := by
    rw [← hlabel]
    exact E.raw_lift true C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  have hright : (E.raw false (PacketLabel.root m)).lift = E.lift false C.firstBand := by
    rw [← hlabel]
    exact E.raw_lift false C.firstBand (prefixCoefficients (0 : Space m) C.firstBand)
  have hztrue : z ∈ E.domain true (PacketLabel.root m) := by
    have hzroom : z ∈ (T.geometry.room true p).domain := by
      rw [coupledDomain_eq_below_side T.geometry true hp] at hz
      exact hz.1.1
    exact hraw true hzroom
  have hzfalse : z ∈ E.domain false (PacketLabel.root m) := by
    have hzroom : z ∈ (T.geometry.room false p).domain := by
      rw [coupledDomain_eq_below_side T.geometry false hp] at hz
      exact hz.2.1
    exact hraw false hzroom
  exact Hilbert16.Separation.root_evaluations_eq C.toPacketAtlas
    (E.raw true (PacketLabel.root m)) (E.raw false (PacketLabel.root m))
    (hleft.trans (E.root_lifts.trans hright.symm)) hztrue hzfalse

/-- The two first-band coupled packets agree: both values are the first-band raw root value.
Source: 03-separation.tex:114–120,270–294. -/
theorem rootCoupledPacket_value_eq (E : PacketEvaluation C T) {p : Fin m} (hp : p.val = 0)
    (H : RateThreshold m)
    (hcover : ∀ sign, ∀ z ∈ T.admittedRegion H sign p .band,
      z ∈ E.domain sign (PacketLabel.root m)) (z : ℂ) :
    (rootCoupledPacket E true hp H (hcover true)).value z =
      (rootCoupledPacket E false hp H (hcover false)).value z := rfl

/-- First-band determination scales agree on the overlap of the coupled domains. -/
theorem root_lateral_scale_eq (E : PacketEvaluation C T) {p : Fin m} (hp : p.val = 0)
    {z : ℂ}
    (hz : z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p)
    (l : Fin m) :
    (T.geometry.determination true p).scale l z =
      (T.geometry.determination false p).scale l z := by
  have hband : p = C.firstBand := eq_firstBand_of_val_zero (C := C) hp
  have hztrue : z ∈ (T.geometry.room true p).domain := by
    have hz' := hz
    rw [coupledDomain_eq_below_side T.geometry true hp] at hz'
    exact hz'.1.1
  have hzfalse : z ∈ (T.geometry.room false p).domain := by
    have hz' := hz
    rw [coupledDomain_eq_below_side T.geometry false hp] at hz'
    exact hz'.2.1
  subst hband
  exact congrArg Complex.exp
    (Hilbert16.Separation.root_logarithms_eq E hztrue hzfalse l)

/-- The two first-band coupled packets have the same rate on the overlap. -/
theorem rootCoupledPacket_rate_eq (E : PacketEvaluation C T) {p : Fin m} (hp : p.val = 0)
    (H : RateThreshold m)
    (hcover : ∀ sign, ∀ z ∈ T.admittedRegion H sign p .band,
      z ∈ E.domain sign (PacketLabel.root m)) (l : Fin m) (_hl : p ≤ l) {z : ℂ}
    (hz : z ∈ coupledDomain T.geometry true p ∩ coupledDomain T.geometry false p) :
    (rootCoupledPacket E true hp H (hcover true)).rate l z =
      (rootCoupledPacket E false hp H (hcover false)).rate l z := by
  change (T.geometry.determination true p).scale l z =
    (T.geometry.determination false p).scale l z
  exact root_lateral_scale_eq E hp hz l

#print axioms eq_firstBand_of_val_zero
#print axioms root_lateral_jet_eq
#print axioms rootCoupledPacket_value_eq
#print axioms root_lateral_scale_eq
#print axioms rootCoupledPacket_rate_eq

end Hilbert16.RootTargets
