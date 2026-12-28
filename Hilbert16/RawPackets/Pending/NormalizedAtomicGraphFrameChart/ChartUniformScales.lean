import Hilbert16.Blueprint.FlagCalculus.BackgroundReevaluation
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LocalRecovery
import Hilbert16.Separation.Flags
/-! # Uniform scale comparison on fixed ordinary rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Change only the ordinary coordinates of the selected reference point.
Source: 02-flags.tex:192–259. -/
def realFlagFixedFreePoint {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (q : ℕ) (t : Space n) : Space (n + k) :=
  Fin.append t (fun j => C.reference q (Fin.natAdd n j))

theorem realFlagFixedFreePoint_reference {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (q : ℕ) :
    realFlagFixedFreePoint C q (fun j => C.reference q (Fin.castAdd k j)) = C.reference q := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [realFlagFixedFreePoint]

theorem realFlagFixedFreePoint_mem {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (q : ℕ) (t : Space n) (ht : t ∈ C.ordinaryDomain) :
    realFlagFixedFreePoint C q t ∈ C.domain := by
  exact ⟨by simpa only [realFlagFixedFreePoint, Fin.append_left] using ht,
    by simpa only [realFlagFixedFreePoint, Fin.append_right] using C.reference_free q⟩

/-- Actual chart scales at fixed free values are the same triangular
background reevaluation, at every ordinary point of the chart.
Source: 02-flags.tex:25–49,192–217. -/
theorem realFlagScale_background_reevaluation {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : RealFlagCoordinates F n b) (q : ℕ) (t : Space n)
    (ht : t ∈ C.ordinaryDomain) :
    C.scale (realFlagFixedFreePoint C q t) = C.flag.backgroundVariation.scale q (C.background t) := by
  apply C.flag.backgroundVariation.unique_scales
  · intro i
    exact C.positive t ht _ (C.reference_free q) i
  · intro j
    have h := C.free_identity _ (C.reference_ordinary q) _ (C.reference_free q) j
    change C.scale (realFlagFixedFreePoint C q
      (fun l => C.reference q (Fin.castAdd k l))) (F.freeNode j) =
      C.reference q (Fin.natAdd n j) at h
    rw [realFlagFixedFreePoint_reference C q] at h
    exact (C.free_identity t ht _ (C.reference_free q) j).trans
      (h.symm.trans (congrFun (C.reference_scale q) (F.freeNode j)).symm)
  · intro i hi
    exact C.dependency t ht _ (C.reference_free q) i hi

/-- Varying over the whole ordinary room keeps the actual backgrounds in
the same fixed background box. No convergence of the ordinary test is used.
Source: 02-flags.tex:197–259. -/
theorem realFlag_background_sampling {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (O : Set (Space n)) (hO : O ⊆ C.ordinaryDomain) :
    Tendsto (fun qt : ℕ × Space n => (qt.1, C.background qt.2))
      ((atTop : Filter ℕ) ×ˢ principal O) (backgroundVariationFilter m C.backgroundBound) := by
  apply tendsto_fst.prodMk
  apply tendsto_principal.mpr
  apply eventually_prod_principal_iff.mpr
  exact Eventually.of_forall fun q t ht i =>
    (norm_le_pi_norm (C.background t) i).trans (C.background_bounded t (hO ht))

/-- The actual constructed background variation supplies one ordered scale
family uniformly over the entire ordinary room. On that room it agrees
with the independent real chart at its fixed selected free values.
Source: 02-flags.tex:197–259. -/
def realFlagUniformFamily {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (O : Set (Space n)) (hO : O ⊆ C.ordinaryDomain) :
    Hilbert16.Separation.OrderedScaleFamily ((atTop : Filter ℕ) ×ˢ principal O) m := by
  let H := Classical.choice (bounded_background_stability C.flag C.flag_saturated C.flag.backgroundVariation)
  exact {
    value := fun i qt => C.flag.backgroundVariation.scale qt.1 (C.background qt.2) i
    positive := fun i qt => C.flag.backgroundVariation.positive qt.1 (C.background qt.2) i
    divergent := fun i => (H.divergent C.backgroundBound C.backgroundBound_positive.le i).comp
      (realFlag_background_sampling C O hO)
    separated := fun i j hij => (H.separated C.backgroundBound C.backgroundBound_positive.le i j hij).comp
      (realFlag_background_sampling C O hO) }

theorem realFlagUniformFamily_agrees {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (O : Set (Space n)) (hO : O ⊆ C.ordinaryDomain)
    (q : ℕ) (t : Space n) (ht : t ∈ O) (i : Fin m) :
    (realFlagUniformFamily C O hO).value i (q, t) = C.scale (realFlagFixedFreePoint C q t) i := by
  exact (congrFun (realFlagScale_background_reevaluation C q t (hO ht)) i).symm

end Hilbert16.RawPackets
