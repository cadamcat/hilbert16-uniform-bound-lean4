import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
/-! # Independent one-rate coordinates and a bounded middle time shift -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

abbrev mixedIntegerOrdinaryCount (S : MixedSpec) := mixedBoundedWParameterCount S + 1
abbrev MixedIntegerPoint (S : MixedSpec) (𝕜 : Type*) :=
  Fin (1 + S.left.count + S.right.count + 1 + mixedIntegerOrdinaryCount S) → 𝕜

def mixedIntegerParameter {𝕜 : Type*} {p : ℕ} (δ : 𝕜) (ξ : Fin p → 𝕜) : Fin (p+1) → 𝕜 := Fin.cons δ ξ

def mixedIntegerPack {𝕜 : Type*} (S : MixedSpec) (t : 𝕜) (E : Fin S.left.count → 𝕜)
    (H : Fin S.right.count → 𝕜) (y : 𝕜) (α : Fin (mixedIntegerOrdinaryCount S) → 𝕜) :
    MixedIntegerPoint S 𝕜 :=
  Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => y)) α

def mixedIntegerTime {𝕜 : Type*} (S : MixedSpec) (x : MixedIntegerPoint S 𝕜) : 𝕜 :=
  x (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))))
def mixedIntegerLeft {𝕜 : Type*} (S : MixedSpec) (x : MixedIntegerPoint S 𝕜) (j : Fin S.left.count) : 𝕜 :=
  x (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd 1 j))))
def mixedIntegerRight {𝕜 : Type*} (S : MixedSpec) (x : MixedIntegerPoint S 𝕜) (j : Fin S.right.count) : 𝕜 :=
  x (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd (1+S.left.count) j)))
def mixedIntegerState {𝕜 : Type*} (S : MixedSpec) (x : MixedIntegerPoint S 𝕜) : 𝕜 :=
  x (Fin.castAdd _ (Fin.natAdd (1+S.left.count+S.right.count) (0 : Fin 1)))
def mixedIntegerOrdinary {𝕜 : Type*} (S : MixedSpec) (x : MixedIntegerPoint S 𝕜)
    (j : Fin (mixedIntegerOrdinaryCount S)) : 𝕜 :=
  x (Fin.natAdd (1+S.left.count+S.right.count+1) j)

def mixedIntegerOldTime {𝕜 : Type*} [CommRing 𝕜] (S : MixedSpec) (x : MixedIntegerPoint S 𝕜) : 𝕜 :=
  mixedIntegerOrdinary S x 0 + (1-2*mixedIntegerOrdinary S x 0)*mixedIntegerTime S x

/-- The time shift and every old bounded copy are independent arguments. -/
def mixedIntegerToGauge {𝕜 : Type*} [CommRing 𝕜] (S : MixedSpec) (x : MixedIntegerPoint S 𝕜) :
    MixedBoundedWPoint S 𝕜 :=
  mixedBoundedWPack S (mixedIntegerOldTime S x) (mixedIntegerState S x)
    (mixedIntegerLeft S x) (mixedIntegerRight S x) (fun j => mixedIntegerOrdinary S x j.succ)

theorem mixedIntegerToGauge_pack {𝕜 : Type*} [CommRing 𝕜] (S : MixedSpec) (t y δ : 𝕜)
    (E : Fin S.left.count → 𝕜) (H : Fin S.right.count → 𝕜)
    (ξ : Fin (mixedBoundedWParameterCount S) → 𝕜) :
    mixedIntegerToGauge S (mixedIntegerPack S t E H y (mixedIntegerParameter δ ξ)) =
      mixedBoundedWPack S (δ+(1-2*δ)*t) y E H ξ := by
  have ht : mixedIntegerTime S (mixedIntegerPack S t E H y (mixedIntegerParameter δ ξ)) = t := by
    simp [mixedIntegerTime, mixedIntegerPack]
  have hy : mixedIntegerState S (mixedIntegerPack S t E H y (mixedIntegerParameter δ ξ)) = y := by
    simp [mixedIntegerState, mixedIntegerPack]
  have hE : mixedIntegerLeft S (mixedIntegerPack S t E H y (mixedIntegerParameter δ ξ)) = E := by
    ext j; simp [mixedIntegerLeft, mixedIntegerPack]
  have hH : mixedIntegerRight S (mixedIntegerPack S t E H y (mixedIntegerParameter δ ξ)) = H := by
    ext j; simp [mixedIntegerRight, mixedIntegerPack]
  have hα : mixedIntegerOrdinary S (mixedIntegerPack S t E H y (mixedIntegerParameter δ ξ)) =
      mixedIntegerParameter δ ξ := by ext j; simp [mixedIntegerOrdinary, mixedIntegerPack]
  unfold mixedIntegerToGauge mixedIntegerOldTime
  rw [ht, hy, hE, hH, hα]
  rfl

theorem mixedIntegerToGauge_analytic (S : MixedSpec) (x : MixedIntegerPoint S ℂ) :
    AnalyticAt ℂ (mixedIntegerToGauge S) x := by
  have hp (j : Fin (1+S.left.count+S.right.count+1+mixedIntegerOrdinaryCount S)) :
      AnalyticAt ℂ (fun x : MixedIntegerPoint S ℂ => x j) x :=
    (ContinuousLinearMap.proj j : MixedIntegerPoint S ℂ →L[ℂ] ℂ).analyticAt x
  have ht : AnalyticAt ℂ (mixedIntegerOldTime S) x :=
    (hp _).add ((analyticAt_const.sub (analyticAt_const.mul (hp _))).mul (hp _))
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · fin_cases j
    · simpa [mixedIntegerToGauge, mixedBoundedWPack] using! ht
    · simpa [mixedIntegerToGauge, mixedBoundedWPack, mixedIntegerState] using! hp
        (Fin.castAdd _ (Fin.natAdd (1+S.left.count+S.right.count) (0 : Fin 1)))
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [mixedIntegerToGauge, mixedBoundedWPack, mixedBoundedWFieldParameter,
          Fin.append_right, Fin.append_left, mixedIntegerLeft] using! hp _
      · simpa only [mixedIntegerToGauge, mixedBoundedWPack, mixedBoundedWFieldParameter,
          Fin.append_right, Fin.append_left, mixedIntegerRight] using! hp _
    · simpa only [mixedIntegerToGauge, mixedBoundedWPack, mixedBoundedWFieldParameter,
        Fin.append_right, mixedIntegerOrdinary] using! hp _

theorem mixedIntegerToGauge_real (S : MixedSpec) (x : MixedIntegerPoint S ℝ) :
    mixedIntegerToGauge S (complexify x) = complexify (mixedIntegerToGauge S x) := by
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · fin_cases j <;> simp [mixedIntegerToGauge, mixedBoundedWPack, complexify, mixedIntegerOldTime,
      mixedIntegerOrdinary, mixedIntegerTime, mixedIntegerState, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_sub]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [mixedIntegerToGauge, mixedBoundedWPack, mixedBoundedWFieldParameter,
          complexify, mixedIntegerLeft, mixedIntegerRight]
    · simp [mixedIntegerToGauge, mixedBoundedWPack, mixedBoundedWFieldParameter,
        complexify, mixedIntegerOrdinary]

end Hilbert16.RawPackets
