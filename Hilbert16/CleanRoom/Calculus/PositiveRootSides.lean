import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.PackageProofs.TerminalIsolation.CentralGeometry
/-! # The points of the first band below the real ray, read through the other side

The rooms of the bands after the first lie above the real ray. The room of the first band of one side reaches below
the ray at most to the good contour of the other side (`first_lower`), and the room of the first band of the other side
contains the ray (`root_ray`), so a usable point of the first band below the ray is a usable point of the first band
of the other side above the ray. There the zero-prefix raws of both sides are the root raws, which agree with the
central function (`root_identity`), at the same lift (`root_lifts`), so their jets agree.
Source: `03-separation.tex:270–294`; `02-flags.tex:581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The zero-prefix label of the first band is the root label. -/
theorem zeroLabel_eq_root {j : Fin m} (hj : j.val = 0) : (⟨j.castSucc, 0⟩ : PacketLabel m) = PacketLabel.root m := by
  obtain ⟨jv, hjlt⟩ := j
  simp only at hj
  subst hj
  exact Sigma.ext (Fin.ext (by simp [PacketLabel.root])) (heq_of_eq (funext fun i => Fin.elim0 i))

/-- At one lifted point the root raws of the two sides have the same jets. -/
theorem germJet_root_sides (C : PacketCore Tag F n b) (sign : Bool) {t : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (C.raw sign (PacketLabel.root m)) t x)
    (r' : RepresentativeAt (C.raw (!sign) (PacketLabel.root m)) t x) (w : List (ComplexDerivativeSlot (n + k))) :
    germJet (C.raw sign (PacketLabel.root m)) t x w = germJet (C.raw (!sign) (PacketLabel.root m)) t x w := by
  obtain ⟨c⟩ := C.root_coverage sign r.representative x r.contains
  have toCentral : ∀ (s : Bool) (ρ : RepresentativeAt (C.raw s (PacketLabel.root m)) t x),
      (C.raw s (PacketLabel.root m)).value ρ.representative =ᶠ[𝓝 x] C.central.value c.representative := by
    intro s ρ
    filter_upwards [((C.raw s (PacketLabel.root m)).domain_open ρ.representative).mem_nhds ρ.contains,
      (C.central.domain_open c.representative).mem_nhds c.contains] with y hy hy'
    exact C.root_identity s t y ⟨ρ.representative, hy, ρ.same_lift⟩
      ⟨c.representative, hy', c.same_lift.trans r.same_lift⟩
  rw [germJet_eq r, germJet_eq r']
  exact ((complexIndependentJet_eventuallyEq (toCentral sign r) w).trans
    (complexIndependentJet_eventuallyEq (toCentral (!sign) r') w).symm).self_of_nhds

/-- At a point in the domains of the zero-prefix raws of the first band of both sides, an evaluation has the same
jets of both. -/
theorem raw_jet_root_sides {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) {j : Fin m} (hj : j.val = 0) {z : ℂ}
    (hz : z ∈ E.domain sign ⟨j.castSucc, 0⟩) (hz' : z ∈ E.domain (!sign) ⟨j.castSucc, 0⟩)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign ⟨j.castSucc, 0⟩).jet w z = (E.raw (!sign) ⟨j.castSucc, 0⟩).jet w z := by
  have hjf : j = C.firstBand := Fin.ext (hj.trans C.firstBand_zero.symm)
  have hlift : E.lift sign j = E.lift (!sign) j := by
    subst hjf
    cases sign <;> simp only [Bool.not_true, Bool.not_false, E.root_lifts]
  obtain ⟨r⟩ := evaluation_rep (E.raw sign ⟨j.castSucc, 0⟩) hz
  obtain ⟨r'⟩ := evaluation_rep (E.raw (!sign) ⟨j.castSucc, 0⟩) hz'
  rw [evaluation_jet_eq_germJet _ hz, evaluation_jet_eq_germJet _ hz', E.raw_lift, E.raw_lift, ← hlift]
  rw [E.raw_lift] at r r'
  rw [← hlift] at r'
  have hl := zeroLabel_eq_root hj
  rw [hl] at r r' ⊢
  exact germJet_root_sides C sign r r' w

/-- The signed heights of the two sides are opposite. -/
theorem signedHeight_not (sign : Bool) (z : ℂ) : signedHeight (!sign) z = -signedHeight sign z := by
  cases sign <;> simp [signedHeight, lateralSign]

/-- A usable point of a band below the real ray lies in the first band, and is a usable point of the first band of
the other side above the ray. -/
theorem usable_other_side {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (usable : z ∈ usablePacketBand T sign j) (neg : signedHeight sign z < 0) :
    j.val = 0 ∧ z ∈ usablePacketBand T (!sign) j ∧ 0 < signedHeight (!sign) z := by
  have hj0 : j.val = 0 := by
    by_contra hj
    have := Hilbert16.PackageProofs.TerminalIsolation.signedHeight_positive_of_nonroot T.geometry
      (Nat.pos_of_ne_zero hj) usable.1
    linarith
  have hstart : T.geometry.commonStart < z.re := T.geometry.commonStart_lt_of_mem_room usable.1
  have hst : ((T.geometry.room (!sign) j)).start < z.re := by rw [T.geometry.common_start]; exact hstart
  have hflip := signedHeight_not sign z
  have hfirst := T.geometry.first_lower j hj0 sign z.re hstart
  have hray := T.geometry.root_ray j hj0 (!sign) z.re hst
  have hlowRay : (T.geometry.room (!sign) j).lower z.re < 0 := by
    simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] using hray.2.1
  obtain ⟨o1, o2, o3⟩ := (T.geometry.room (!sign) j).ordered z.re hst
  have hcw := (T.geometry.room (!sign) j).collar_positive z.re hst
  have hsw := (T.geometry.room (!sign) j).side_positive z.re hst
  have hlow : (T.geometry.room sign j).lower z.re < signedHeight sign z := usable.1.2.1
  have hbelow : signedHeight (!sign) z < (T.geometry.room (!sign) j).good z.re := by
    rw [hflip]
    linarith
  refine ⟨hj0, ⟨⟨hst, by rw [hflip]; linarith, by linarith⟩, by linarith⟩, by rw [hflip]; linarith⟩

#print axioms zeroLabel_eq_root
#print axioms germJet_root_sides
#print axioms raw_jet_root_sides
#print axioms signedHeight_not
#print axioms usable_other_side

end Hilbert16.CleanRoom
