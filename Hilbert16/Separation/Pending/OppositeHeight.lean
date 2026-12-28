import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.GoodPhase
/-!
A point of the coupled domain below the real ray, for its own lateral sign, lies
in the coupled domain of the other sign, provided the first-band room of each
side reaches below the ray at most to the good contour of the other side.
Source: 03-separation.tex:276–277; 02-flags.tex:581–634.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k}

-- Proof sketch. Let u = z.re, h = signedHeight sign z < 0, and obtain j ≤ p with z in room sign j
-- from hz. If 0 < j.val, `signedHeight_positive_of_nonroot` contradicts h < 0, so j.val = 0.
-- signedHeight (!sign) z = -h (`lateralSign`, cases on sign). In room (!sign) j: start is the common
-- start (`common_start`, z.re > start from hz); lower < 0 < -h by `root_ray` at u (lower u < 0 since
-- the real point u is in the domain); -h < -lower (sign) u ≤ good (!sign) u (hlower, and
-- lower < h from hz) < upper by `ordered`. The coupled-domain clause at j: if j < p then
-- -h < good + collarWidth (collar_positive); else -h < good < side (`ordered`).
theorem coupledDomain_opposite_of_neg_height_of_lower {P : FreePath F} (geom : AngularGeometry P)
    (p : Fin m) (hlower : ∀ (j : Fin m), j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      geom.commonStart < u → -(geom.room sign j).lower u ≤ (geom.room (!sign) j).good u)
    {sign : Bool} {z : ℂ} (hz : z ∈ coupledDomain geom sign p)
    (hneg : signedHeight sign z < 0) :
    z ∈ coupledDomain geom (!sign) p := by
  obtain ⟨j, hjp, hzj, hstop⟩ := hz
  have hjzero : j.val = 0 := by
    by_contra hj
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
    have hpos := signedHeight_positive_of_nonroot geom hjpos hzj
    linarith
  have hstart : geom.commonStart < z.re := by
    simpa only [geom.common_start] using hzj.1
  have hflip : signedHeight (!sign) z = -signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have hroomStartOpp : (geom.room (!sign) j).start < z.re := by
    rw [geom.common_start]
    exact hstart
  have hroot := geom.root_ray j hjzero (!sign) z.re hroomStartOpp
  have hlowerRoot : (geom.room (!sign) j).lower z.re < 0 := by
    simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
      using hroot.2.1
  have hheightPos : 0 < signedHeight (!sign) z := by
    rw [hflip]
    linarith
  have hcollarOpp := (geom.room (!sign) j).collar_positive z.re hroomStartOpp
  have hsideWidthOpp := (geom.room (!sign) j).side_positive z.re hroomStartOpp
  have horderOpp := (geom.room (!sign) j).ordered z.re hroomStartOpp
  have hgoodltupper : (geom.room (!sign) j).good z.re <
      (geom.room (!sign) j).upper z.re := by
    linarith
  have hnegLower : signedHeight (!sign) z < -(geom.room sign j).lower z.re := by
    calc
      signedHeight (!sign) z = -signedHeight sign z := hflip
      _ < -(geom.room sign j).lower z.re := neg_lt_neg hzj.2.1
  have hgoodbound : signedHeight (!sign) z < (geom.room (!sign) j).good z.re :=
    hnegLower.trans_le (hlower j hjzero sign z.re hstart)
  have hzOpp : z ∈ (geom.room (!sign) j).domain := by
    refine ⟨hroomStartOpp, hlowerRoot.trans hheightPos,
      hgoodbound.trans hgoodltupper⟩
  have hgoodltSide : (geom.room (!sign) j).good z.re <
      (geom.room (!sign) j).side z.re := by
    linarith
  refine ⟨j, hjp, hzOpp, ?_⟩
  by_cases hj : j < p
  · have hcollarStop : signedHeight (!sign) z <
        (geom.room (!sign) j).good z.re + (geom.room (!sign) j).collarWidth z.re := by
      linarith
    simpa only [hj, ↓reduceIte] using hcollarStop
  · have hjEq : j = p := le_antisymm hjp (le_of_not_gt hj)
    subst j
    have hsideStop : signedHeight (!sign) z < (geom.room (!sign) p).side z.re := by
      exact hgoodbound.trans hgoodltSide
    simpa only [lt_self_iff_false, ite_false] using hsideStop

end Hilbert16.Separation
